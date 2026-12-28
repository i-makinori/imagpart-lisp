"""複素函数の上の Pure Lisp と、その上の Pure Lisp（Lisp on Lisp）。出力: complex_lisp.png
S式の実体は整数係数の多項式 h(z)（疎な辞書 {指数: 係数}）である。
  nil = 0,  n番目のアトム = n*z,  cons(f,g)(z) = 1 + z*( f(z^2) + z*g(z^2) )
  h(0)=1 なら cons、h(0)=0 ならアトム。car / cdr は k=(h-1)/z の偶部 / 奇部。
必要: numpy, matplotlib（日本語フォントは手元にあるものを自動で選ぶ）
"""
import sys, re, time, threading
import numpy as np
sys.setrecursionlimit(10**6); threading.stack_size(1<<29)

# ---------- 1. 函数の演算としての Lisp の5つの基本操作 ----------
class Poly:                       # 正則函数としてのS式
    NIL = {}
    @staticmethod
    def atom_n(n): return {1: n}
    @staticmethod
    def cons(f, g):               # 1 + z f(z^2) + z^2 g(z^2)
        h = {0: 1}
        for e, c in f.items(): h[2*e+1] = c
        for e, c in g.items(): h[2*e+2] = c
        return h
    @staticmethod
    def atom(h): return h.get(0, 0) == 0                      # h(0)=0 か
    @staticmethod
    def car(h): return {(e-1)//2: c for e, c in h.items() if e and e % 2 == 1}   # k の偶部
    @staticmethod
    def cdr(h): return {(e-2)//2: c for e, c in h.items() if e and e % 2 == 0}   # k の奇部
    @staticmethod
    def eq(f, g): return Poly.atom(f) and Poly.atom(g) and f == g   # アトムとして f-g=0
class Pair:                       # 照合用: 普通のLisp（組のデータ構造）
    NIL = 0
    atom_n = staticmethod(lambda n: n)
    cons = staticmethod(lambda f, g: (f, g))
    atom = staticmethod(lambda h: not isinstance(h, tuple))
    car = staticmethod(lambda h: h[0]); cdr = staticmethod(lambda h: h[1])
    eq = staticmethod(lambda f, g: not isinstance(f, tuple) and not isinstance(g, tuple) and f == g)

# ---------- 2. 読み書き ----------
names = ['nil']
def num(s):
    if s not in names: names.append(s)
    return names.index(s)
for s in 't quote atom eq car cdr cons cond lambda label'.split(): num(s)
def parse(src):
    tk = re.findall(r"[()']|[^\s()']+", src); i = 0
    def rd():
        nonlocal i
        x = tk[i]; i += 1
        if x == "'": return ['quote', rd()]
        if x != '(': return x
        l = []
        while tk[i] != ')': l.append(rd())
        i += 1; return l
    return rd()
def build(x, K):
    if isinstance(x, str): return K.NIL if x == 'nil' else K.atom_n(num(x))
    r = K.NIL
    for y in reversed(x): r = K.cons(build(y, K), r)
    return r
def show(h, K):
    if K.atom(h):
        return names[h.get(1, 0) if K is Poly else h]
    s = []
    while not K.atom(h): s.append(show(K.car(h), K)); h = K.cdr(h)
    t = show(h, K); return '(' + ' '.join(s) + ('' if t == 'nil' else ' . '+t) + ')'

# ---------- 3. 土台の eval（基本操作しか使わない） ----------
class Lisp:
    def __init__(s, K, trace=False):
        s.K = K; s.steps = 0; s.trace = [] if trace else None
        s.S = {n: K.atom_n(num(n)) for n in names[1:11]}
    def look(s, x, a):
        K = s.K
        while not K.atom(a):
            p = K.car(a)
            if K.eq(K.car(p), x): return K.cdr(p)
            a = K.cdr(a)
        raise NameError(show(x, K))
    def ev(s, e, a):
        r = s._ev(e, a)
        if s.trace is not None: s.trace.append(r)
        return r
    def _ev(s, e, a):
        K = s.K; S = s.S; car, cdr, eq = K.car, K.cdr, K.eq
        while True:
            s.steps += 1
            if K.atom(e): return s.look(e, a)
            f = car(e); r = cdr(e)
            if K.atom(f):
                if eq(f, S['quote']): return car(r)
                if eq(f, S['cond']):
                    while True:
                        c = car(r); v = s.ev(car(c), a)
                        if not eq(v, K.NIL): break
                        r = cdr(r)
                    e = car(cdr(c)); continue
                if eq(f, S['atom']): return S['t'] if K.atom(s.ev(car(r), a)) else K.NIL
                if eq(f, S['car']): return car(s.ev(car(r), a))
                if eq(f, S['cdr']): return cdr(s.ev(car(r), a))
                if eq(f, S['cons']): return K.cons(s.ev(car(r), a), s.ev(car(cdr(r)), a))
                if eq(f, S['eq']): return S['t'] if eq(s.ev(car(r), a), s.ev(car(cdr(r)), a)) else K.NIL
                e = K.cons(s.look(f, a), r); continue
            if eq(car(f), S['label']):
                a = K.cons(K.cons(car(cdr(f)), f), a); e = K.cons(car(cdr(cdr(f))), r); continue
            if eq(car(f), S['lambda']):
                ps = car(cdr(f)); new = a
                while not K.atom(ps):
                    new = K.cons(K.cons(car(ps), s.ev(car(r), a)), new); ps = cdr(ps); r = cdr(r)
                a = new; e = car(cdr(cdr(f))); continue
            raise SyntaxError(show(e, K))

# ---------- 4. Lisp で書いた Lisp ----------
DEFS = dict(
 look="(lambda (x y) (cond ((eq (car (car y)) x) (cdr (car y))) ('t (look x (cdr y)))))",
 evcon="""(lambda (c a) (cond ((eq (eval (car (car c)) a) 'nil) (evcon (cdr c) a))
                              ('t (eval (car (cdr (car c))) a))))""",
 bind="""(lambda (p r a b) (cond ((atom p) b)
            ('t (bind (cdr p) (cdr r) a (cons (cons (car p) (eval (car r) a)) b)))))""",
 eval="""(lambda (e a) (cond
   ((atom e) (look e a))
   ((atom (car e)) (cond
      ((eq (car e) 'quote) (car (cdr e)))
      ((eq (car e) 'cond)  (evcon (cdr e) a))
      ((eq (car e) 'atom)  (atom (eval (car (cdr e)) a)))
      ((eq (car e) 'car)   (car (eval (car (cdr e)) a)))
      ((eq (car e) 'cdr)   (cdr (eval (car (cdr e)) a)))
      ((eq (car e) 'cons)  (cons (eval (car (cdr e)) a) (eval (car (cdr (cdr e))) a)))
      ((eq (car e) 'eq)    (eq (eval (car (cdr e)) a) (eval (car (cdr (cdr e))) a)))
      ('t (eval (cons (look (car e) a) (cdr e)) a))))
   ((eq (car (car e)) 'label)
      (eval (cons (car (cdr (cdr (car e)))) (cdr e)) (cons (cons (car (cdr (car e))) (car e)) a)))
   ((eq (car (car e)) 'lambda)
      (eval (car (cdr (cdr (car e)))) (bind (car (cdr (car e))) (cdr e) a a)))))""")
def on_lisp(prog):                # prog を「Lispで書いたeval」に渡す式を作る
    return [['lambda', list(DEFS), ['eval', ['quote', prog], ['quote', 'nil']]]] + [['quote', parse(d)] for d in DEFS.values()]
PROG = parse("""((label append (lambda (x y) (cond ((atom x) y)
                 ('t (cons (car x) (append (cdr x) y)))))) '(a b) '(c d))""")

def main():
    L1 = on_lisp(PROG); L2 = on_lisp(L1); out = {}
    for K, lev, src in [(Poly, 0, PROG), (Poly, 1, L1), (Pair, 0, PROG), (Pair, 1, L1), (Pair, 2, L2)]:
        t = time.time(); e = build(src, K); M = Lisp(K, trace=(K is Poly)); v = M.ev(e, K.NIL)
        out[K, lev] = (e, v, M.trace)
        print(K.__name__, 'level', lev, '->', show(v, K), '| eval steps', M.steps, '| %.1fs' % (time.time()-t), flush=True)
        if K is Poly: print('   program polynomial: terms', len(e), ' degree has', len(str(max(e))), 'digits')
    e1, v1, tr = out[Poly, 1]
    assert v1 == out[Poly, 0][1]; print('level 0 と 1 の答えは多項式として一致:', sorted(v1.items()))
    # car/cdr が本当に函数の偶部・奇部であることの数値確認
    F = lambda h, z: sum(c*z**k for k, c in h.items() if k < 3000)
    z = .5+.4j; k = lambda h, w: (F(h, w)-1)/w
    print('car err', abs((k(e1, z)+k(e1, -z))/2-F(Poly.car(e1), z*z)), 'cdr err', abs((k(e1, z)-k(e1, -z))/(2*z)-F(Poly.cdr(e1), z*z)))
    draw(e1, v1, tr)

def draw(U, v, tr):
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    from matplotlib.colors import hsv_to_rgb
    from matplotlib import font_manager
    have = {f.name for f in font_manager.fontManager.ttflist}      # 手元にある日本語フォントだけを使う
    plt.rcParams['font.family'] = [f for f in ('Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic') if f in have][:1] or ['DejaVu Sans']
    z0 = .72*np.exp(1j*1.1); F = lambda h, z: sum(c*z**k for k, c in h.items() if k < 3000)
    seen = {}
    for i, h in enumerate(tr): seen.setdefault(frozenset(h.items()), (i, h))
    pts = np.array([F(h, z0) for _, h in seen.values()], complex); ts = np.array([i for i, _ in seen.values()])
    print('returned values', len(tr), 'distinct', len(seen), ' answer at z0 =', F(v, z0), ' program at z0 =', F(U, z0))
    def phase(h, n=700):
        g = np.linspace(-1, 1, n); X, Y = np.meshgrid(g, g); Z = X+1j*Y; W = np.zeros_like(Z); ok = abs(Z) < .995
        for k, c in h.items():
            if k < 3000: W[ok] += c*Z[ok]**k
        l = np.log2(abs(W)+1e-12); V = .55+.45*(l % 1)
        im = hsv_to_rgb(np.dstack([(np.angle(W)/(2*np.pi)) % 1, np.full(Z.shape, .75), V])); im[~ok] = (.043, .05, .07); return im
    fig, ax = plt.subplots(1, 3, figsize=(20, 7.2), facecolor='#0b0d12')
    ax[0].imshow(phase(U), origin='lower', extent=[-1, 1, -1, 1]); ax[0].set_title('Lisp で書いた Lisp（と入力）という1つの函数', color='w', fontsize=14)
    ax[1].imshow(phase(v), origin='lower', extent=[-1, 1, -1, 1]); ax[1].set_title('答え (a b c d) という函数', color='w', fontsize=14)
    a = ax[2]; a.set_facecolor('k'); s = a.scatter(pts.real, pts.imag, c=ts, s=16, cmap='viridis', alpha=.85)
    w = F(v, z0); a.plot(w.real, w.imag, '*', ms=20, color='#ff5a4d', mec='w'); a.annotate('答え (a b c d)', (w.real, w.imag), xytext=(14, 12), textcoords='offset points', color='w', fontsize=13)
    a.set_title('Lisp on Lisp の実行中に現れた値を1点 z0 で射影', color='w', fontsize=14); a.set_aspect('equal', 'datalim')
    b = fig.colorbar(s, ax=a, fraction=.04); b.set_label('初めて現れた順（eval が返した順番）', color='#ccc'); b.ax.tick_params(colors='#999')
    for q in ax: q.tick_params(colors='#999')
    plt.tight_layout(); plt.savefig('complex_lisp.png', dpi=90, facecolor=fig.get_facecolor())

if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
