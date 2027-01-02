"""実験室の Python 版サーバー。「Lisp」と「λ項」の計算を、Python が多項式の上で行う。必要: numpy
  python lab_server.py [ポート番号] [--open]      --open を付けると、ブラウザも開く
public/index.html をそのまま配り、web/lab.js で2画面の計算だけを差し替える。ほかの3画面は元の JavaScript のまま動く。
接続できるのは手元のパソコンからだけ。計算は要求ごとに別のプロセスで行い、時間が来たら止める。
"""
import base64, json, re, struct, subprocess, sys, threading, webbrowser, zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
LIMIT = 10                     # 秒
BIG = 20000                    # これより項が多ければ、表示を省くか止める

# ================= 計算（子プロセスの側） =================
def clip(s, n): return s[:n] + ' …' if len(s) > n else s
def poly_text(h, k):
    sup = lambda e: str(e).translate(str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹'))
    t = [str(c) if e == 0 else ('' if c == 1 else str(c)) + 'z' + ('' if e == 1 else sup(e)) for e, c in sorted(h.items())[:k]]
    return (' + '.join(t) or '0') + (' + …' if len(h) > k else '')
def cx(z): z = complex(z); return [z.real, z.imag]
def is_sexp(h):                # 多項式が、S式を表しているか
    from complex_lisp import Poly
    while h.get(0, 0) == 1:
        if not is_sexp(Poly.car(h)): return False
        h = Poly.cdr(h)
    return not h or (list(h) == [1] and h[1] > 0)
def check(src):                # 式がちょうど1つあるか（parse は括弧の過不足を調べない）
    depth = done = 0; quoted = False
    for t in re.findall(r"[()']|[^\s()']+", src):
        if done: raise ValueError('閉じ括弧が多すぎます' if t == ')' else '式が2つ以上あります。1つだけ書いてください')
        if t == "'": quoted = True; continue
        if t == ')' and (quoted or depth == 0): raise ValueError("' の後に式がありません" if quoted else '閉じ括弧が多すぎます')
        depth += (t == '(') - (t == ')'); quoted = False; done = depth == 0
    if not done: raise ValueError('式が途中で終わっています')
def phase(h, n=260):           # 単位円板の上の値を、偏角を色相、絶対値を濃淡にした PNG にする
    import numpy as np
    g = np.linspace(-1, 1, n); X, Y = np.meshgrid(g, -g); Z = X + 1j*Y; W = np.zeros_like(Z); ok = abs(Z) < .995
    for e, c in h.items():
        if e < 3000: W[ok] += c*Z[ok]**e
    l = np.log2(abs(W) + 1e-12); V = .55 + .45*(l % 1); H = (np.angle(W)/(2*np.pi) % 1)*6
    f = lambda k: V*(1 - .75*np.clip(np.minimum((k + H) % 6, 4 - (k + H) % 6), 0, 1))
    im = np.round(255*np.dstack([f(5), f(3), f(1)])).astype(np.uint8); im[~ok] = (11, 13, 18)
    chunk = lambda t, b: struct.pack('>I', len(b)) + t + b + struct.pack('>I', zlib.crc32(t + b))
    png = b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', n, n, 8, 2, 0, 0, 0)) + chunk(b'IDAT', zlib.compress(b''.join(b'\0' + r.tobytes() for r in im))) + chunk(b'IEND', b'')
    return 'data:image/png;base64,' + base64.b64encode(png).decode()

def do_lisp(on_lisp_too, src):
    import complex_lisp as L
    from lisp_dynamics import at
    P = L.Poly; del L.names[11:]                    # lisp_dynamics が足した名前を外し、番号を complex_lisp.py とそろえる
    z0 = .72*L.np.exp(1.1j); check(src); p = L.parse(src); L.build(p, P)
    e = L.build(L.on_lisp(p) if on_lisp_too else p, P); m = L.Lisp(P, trace=True)
    try: v = m.ev(e, P.NIL)
    except NameError as x: raise ValueError('値の無い名前です: ' + clip(str(x), 200))
    except SyntaxError as x: raise ValueError('評価できない式です: ' + clip(str(x), 200))
    seen = {}
    for h in m.trace: seen.setdefault(frozenset(h.items()), h)        # 同じ値は、初めて現れた1回だけ
    return dict(answer=f'大きすぎるので表示を省きます（{len(v)} 項）' if len(v) > BIG else L.show(v, P) if is_sexp(v) else 'S式ではない多項式です（アトムの car / cdr を取った可能性があります）',
        steps=m.steps, terms=[len(e), len(v)], degree=str(max(e, default=-1)), poly=poly_text(v, 14), value=cx(at(v, z0)), z0=cx(z0),
        points=[cx(at(h, z0)) for h in seen.values()] + [cx(at(v, z0))], phase=phase(v))

def lam_parse(src):            # λ項を読む。自由変数は、初めて現れた順に覚える
    from lisp_dynamics import var, app, lam
    tk = re.findall(r'[λ.()]|[^\sλ.()]+', src.replace('\\', 'λ')); free = []; i = 0
    def term(env):
        nonlocal i
        r = None
        while i < len(tk) and tk[i] != ')': a = atom(env); r = a if r is None else app(r, a)
        if r is None: raise ValueError('項が空です')
        return r
    def atom(env):
        nonlocal i
        x = tk[i]; i += 1
        if x == 'λ':
            vs = []
            while i < len(tk) and tk[i] not in 'λ.()': vs.append(tk[i]); i += 1
            if not vs or i >= len(tk) or tk[i] != '.': raise ValueError('λ の後は「変数.」の形で書いてください')
            i += 1; b = term(vs[::-1] + env)
            for _ in vs: b = lam(b)
            return b
        if x == '(':
            a = term(env)
            if i >= len(tk): raise ValueError('括弧が閉じていません')
            i += 1; return a
        if x == '.': raise ValueError('余分な「.」があります')
        if x in env: return var(env.index(x))
        if x not in free: free.append(x)
        return var(len(env) + free.index(x))
    h = term([])
    if i < len(tk): raise ValueError('閉じ括弧が多すぎます')
    return h, free
def lam_text(h, free, d=0, w=0):                    # w は括弧の要り方：0 = 不要、1 = 函数の位置、2 = 引数の位置
    from lisp_dynamics import tag, fst, snd
    p = [x for x in 'xyzuvwpqrs' if x not in free]; name = lambda d: p[d % len(p)] + (str(d//len(p)) if d >= len(p) else '') if p else f"b{d}'"
    if tag(h) == 0: n = h[1]-1; return name(d-1-n) if n < d else free[n-d]
    if tag(h) == 1: s = lam_text(fst(h), free, d, 1) + ' ' + lam_text(snd(h), free, d, 2); return f'({s})' if w == 2 else s
    s = f'λ{name(d)}.' + lam_text(fst(h), free, d+1); return f'({s})' if w else s
def reducible(h):
    from lisp_dynamics import tag, fst, snd
    if tag(h) == 0: return False
    if tag(h) == 2: return reducible(fst(h))
    return tag(fst(h)) == 2 or reducible(fst(h)) or reducible(snd(h))
def do_lambda(steps, src):
    from lisp_dynamics import beta, at, np
    z0 = .72*np.exp(1.1j); h, free = lam_parse(src); o = [h]; note = ''
    for _ in range(min(steps, 2000)):
        if not reducible(h): note = 'これ以上簡約できません。計算が終わりました。'; break
        g = beta(h)
        if len(g) > BIG: note = '項が大きくなりすぎたので止めました。'; break
        h = g; back = next((k for k, q in enumerate(reversed(o), 1) if q == g), None); o.append(g)
        if back: note = '1歩進んでも同じ項です。止まっていないのに、動きません。' if back == 1 else f'{back} 歩ごとに同じ項に戻ります。振動しています。'; break
    pts = [at(q, z0) for q in o]; move = abs(pts[-1] - pts[-2]) if len(pts) > 1 else None
    if not note and move is not None and move < 1e-9: note = '項は変わり続けていますが、値はほぼ動きません。収束しているようです。'
    return dict(time=len(o)-1, term=clip(lam_text(h, free), 420), poly=poly_text(h, 10), value=cx(pts[-1]),
        move=None if move is None else '0' if move < 1e-15 else re.sub(r'e([+-])0', r'e\1', f'{move:.1e}'), note=note, points=[cx(p) for p in pts])

def worker(kind):              # 標準入力を読み、JSON を1つ書く
    src = sys.stdin.buffer.read().decode('utf-8'); out = {}
    def job():
        try:
            if kind == 'lambda': n, _, t = src.partition('\n'); out.update(do_lambda(int(n) if n.isdecimal() else 0, t))
            else: out.update(do_lisp(kind == 'lisp1', src))
        except ValueError as x: out.update(error=str(x))
    import complex_lisp        # 深い再帰のための設定（スタックの大きさ）も、ここで行われる
    t = threading.Thread(target=job); t.start(); t.join()
    if not out: sys.exit(1)
    sys.stdout.buffer.write(json.dumps(out, ensure_ascii=False).encode('utf-8'))

# ================= サーバー =================
def compute(kind, body):
    try: r = subprocess.run([sys.executable, '-W', 'ignore', __file__, '--worker', kind], input=body, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=LIMIT,
                            **({'creationflags': subprocess.CREATE_NO_WINDOW} if sys.platform == 'win32' else {}))
    except subprocess.TimeoutExpired: return json.dumps({'error': f'{LIMIT} 秒で止めました。止まらない計算かもしれません。'}).encode()
    if r.returncode == 0: return r.stdout
    sys.stderr.write(r.stderr.decode('utf-8', 'replace')[-2000:])
    return json.dumps({'error': '計算が途中で止まりました。入れ子が深すぎるか、止まらない計算かもしれません。'}).encode()
def page():
    s = (ROOT / 'public/index.html').read_text(encoding='utf-8')
    for old, new in [("connect-src 'none'", "connect-src 'self'"), ('</body>', '<script src="lab.js" data-engine="Python"></script>\n</body>')]:
        if s.count(old) != 1: sys.exit(f'public/index.html に「{old}」がちょうど1つ必要です')
        s = s.replace(old, new)
    return s.encode('utf-8')
class Lab(BaseHTTPRequestHandler):
    def reply(self, body, kind='text/plain; charset=utf-8', code=200):
        self.send_response(code); self.send_header('Content-Type', kind); self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store'); self.send_header('X-Content-Type-Options', 'nosniff'); self.end_headers(); self.wfile.write(body)
    def refuse(self, code, text): self.close_connection = True; self.reply(text.encode(), code=code)
    def trusted(self):         # ほかのサイトからの呼び出しを防ぐ
        return self.headers.get('Host') in self.server.hosts
    def do_GET(self):
        if not self.trusted(): return self.refuse(403, 'この名前では接続できません')
        f = self.server.files.get(self.path.split('?')[0])
        self.reply(*f) if f else self.refuse(404, 'ありません')
    def do_POST(self):
        kind = self.path.removeprefix('/api/')
        if not self.trusted() or not self.headers.get('X-Imagpart-Lisp'): return self.refuse(403, '画面から使ってください')
        if kind not in ('lisp0', 'lisp1', 'lambda') or not self.path.startswith('/api/'): return self.refuse(404, 'ありません')
        n = self.headers.get('Content-Length', '')
        if not n.isdecimal(): return self.refuse(411, '長さが要ります')
        if int(n) > 100000: return self.refuse(413, '長すぎます')
        self.reply(compute(kind, self.rfile.read(int(n))), 'application/json')
    def log_message(self, *a): pass
def main(args):
    show = '--open' in args; rest = [a for a in args if a != '--open']; port = rest[0] if rest else '8000'
    if len(rest) > 1 or not port.isdecimal() or not 0 < int(port) < 65536: sys.exit('使い方: python lab_server.py [ポート番号] [--open]')
    try: import numpy
    except ImportError: sys.exit('numpy が必要です。pip install numpy で入れてください。')
    try: srv = ThreadingHTTPServer(('127.0.0.1', int(port)), Lab)
    except OSError as x: sys.exit(f'ポート {port} を使えません（{x.strerror}）。別の番号を付けてください。')
    html = (page(), 'text/html; charset=utf-8')
    srv.hosts = (f'127.0.0.1:{port}', f'localhost:{port}')
    srv.files = {'/': html, '/index.html': html, '/lab.js': ((ROOT / 'web/lab.js').read_bytes(), 'text/javascript; charset=utf-8'), '/icon.png': ((ROOT / 'public/icon.png').read_bytes(), 'image/png')}
    url = f'http://127.0.0.1:{port}/#lisp'
    print(f'実験室（Python 版）: {url}\n止めるには Ctrl+C を押してください。', flush=True)
    if show: webbrowser.open(url)
    try: srv.serve_forever()
    except KeyboardInterrupt: pass
if __name__ == '__main__':
    if sys.argv[1:2] == ['--worker']: worker(sys.argv[2])
    else: main(sys.argv[1:])
