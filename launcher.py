#!/usr/bin/env python3
"""複素函数の実験室 ランチャー（Windows / Linux / macOS）。標準の Python と tkinter だけで動く。
  python launcher.py              起動
  python launcher.py --shortcut   デスクトップに呼び出し用アイコンを置く
"""
import importlib.util, os, queue, shutil, subprocess, sys, threading, webbrowser
from pathlib import Path
HERE = Path(__file__).resolve().parent
WIN = sys.platform == 'win32'; MAC = sys.platform == 'darwin'
NEED = ['numpy', 'matplotlib', 'scipy']
VENV = HERE / '.venv'
VPY = VENV / ('Scripts/python.exe' if WIN else 'bin/python')
# 名前, 説明, 種類, 対象, 引数, 結果の図, 外部ソフト
ITEMS = [
 ('触って試す', None),
 ('実験室アプリ', '平面の写像、Lisp、λ項、アナログ回路、式当てを、ブラウザの画面で動かします。追加の部品は要りません。', 'open', 'public/index.html', [], None, None),
 ('実験室アプリ（Python 版）', '上のアプリの Lisp と λ項を、Python が多項式の上で計算します。「止める」を押すまで動き続けます。', 'py', 'python/lab_server.py', ['--open'], None, None),
 ('議事録（PDF）', '議論のまとめ（公開版）を開きます。', 'open', 'docs/gijiroku.pdf', [], None, None),
 ('Lisp と函数', None),
 ('S式の零点', '深さ5以下のS式すべての零点と、埋め込みの射影を描きます。約1分かかります。', 'py', 'python/lisp_fractal.py', [], 'lisp_fractal.png', None),
 ('Lisp からマンデルブロ', 'cons の意味を変えて、マンデルブロ集合を出します。', 'py', 'python/lisp_mandelbrot.py', [], 'lisp_mandelbrot.png', None),
 ('Lisp on Lisp', '多項式の上で、Lisp で書いた Lisp を走らせます。', 'py', 'python/complex_lisp.py', [], 'complex_lisp.png', None),
 ('計算の力学系', 'Lisp とλ項の計算を、函数の空間の軌道として描きます。約30秒かかります。', 'py', 'python/lisp_dynamics.py', [], 'lisp_dynamics.png', None),
 ('平面と機械', None),
 ('平面をまるごと写す', '場の2乗と、絵の引き戻しを並べて描きます。', 'py', 'python/plane_map.py', [], 'plane_map.png', None),
 ('配線だけの回路', '掛け算をせず、配線だけでジュリア集合を出します。', 'py', 'python/wired.py', [], 'wired_julia.png', None),
 ('配線を学習する', '前後の絵だけから、配線を何枚で当てられるかを調べます。', 'py', 'python/learn_wires.py', [], None, None),
 ('回路の誤差', '部品の誤差で絵がどう崩れるかを描きます。', 'py', 'circuit/analog_sim.py', [], 'analog_mandelbrot.png', None),
 ('SPICE と証明', None),
 ('SPICE で8点を試す', '回路を ngspice で動かし、数式と比べます。', 'py', 'circuit/spice_mandel.py', ['test'], None, 'ngspice'),
 ('SPICE で 32×32 を描く', '回路だけで全体を走査し、数式との不一致を数えます。約1分かかります。', 'py', 'circuit/spice_mandel.py', ['image', '32'], None, 'ngspice'),
 ('電圧から式を当てる', '回路の電圧の列だけから、元の式を提案させます。', 'py', 'circuit/guess_eq.py', [], None, 'ngspice'),
 ('Coq の証明を検査', 'c = -1 がマンデルブロ集合に属する証明を検査します。', 'coq', 'proof/mandel.v', [], None, 'coqc'),
]
def out_dir():
    for d in (HERE / 'output', Path.home() / 'imagpart-lisp-output'):
        try: d.mkdir(parents=True, exist_ok=True); (d / '.t').write_text(''); (d / '.t').unlink(); return d
        except OSError: pass
    raise SystemExit('結果を書き込める場所がありません')
def open_path(p):
    p = Path(p)
    if p.suffix == '.html': webbrowser.open(p.as_uri())
    elif WIN: os.startfile(p)
    else: subprocess.Popen(['open' if MAC else 'xdg-open', str(p)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
def python():
    exe = VPY if VPY.exists() else Path(sys.executable)
    if WIN and exe.name.lower() == 'pythonw.exe': exe = exe.with_name('python.exe')
    return str(exe)
def missing():
    if VPY.exists():
        r = subprocess.run([str(VPY), '-c', 'import ' + ','.join(NEED)], capture_output=True, **quiet()); return [] if r.returncode == 0 else NEED
    return [m for m in NEED if importlib.util.find_spec(m) is None]
def quiet(): return {'creationflags': subprocess.CREATE_NO_WINDOW} if WIN else {}
def command(it, out):
    _, _, kind, target, args, _, _ = it; src = HERE / target
    if kind == 'py': return [python(), '-u', '-W', 'ignore', str(src), *args]
    shutil.copy(src, out / src.name); return ['coqc', src.name]      # 生成物を結果フォルダに置くため写してから検査
def env(): return {**os.environ, 'PYTHONUTF8': '1', 'PYTHONIOENCODING': 'utf-8', 'MPLBACKEND': 'Agg'}
def shortcut():
    title = 'imagpart-lisp'
    if WIN:
        pyw = Path(sys.executable).with_name('pythonw.exe'); pyw = pyw if pyw.exists() else Path(sys.executable)
        q = lambda s: "'" + str(s).replace("'", "''") + "'"
        ps = ("$d=[Environment]::GetFolderPath('Desktop');$s=(New-Object -ComObject WScript.Shell).CreateShortcut((Join-Path $d " + q(title + '.lnk') + "));"
              f"$s.TargetPath={q(pyw)};$s.Arguments={q(chr(34) + str(HERE / 'launcher.py') + chr(34))};$s.WorkingDirectory={q(HERE)};$s.IconLocation={q(HERE / 'icon.ico')};$s.Save()")
        r = subprocess.run(['powershell', '-NoProfile', '-Command', ps], capture_output=True, text=True, **quiet())
        if r.returncode: raise RuntimeError(r.stderr.strip())
        return 'デスクトップ'
    if MAC: raise RuntimeError('macOS では start.sh から起動してください')
    esc = lambda p: '"' + str(p).replace('\\', '\\\\').replace('"', '\\"').replace('$', '\\$').replace('`', '\\`').replace('%', '%%') + '"'
    text = f"[Desktop Entry]\nType=Application\nName=複素函数の実験室\nComment=マンデルブロ集合、Lisp、回路の実験\nExec={esc(sys.executable)} {esc(HERE / 'launcher.py')}\nIcon={HERE / 'icon.png'}\nTerminal=false\nCategories=Education;Science;\n"
    app = Path.home() / '.local/share/applications'; app.mkdir(parents=True, exist_ok=True); (app / 'imagpart-lisp.desktop').write_text(text, encoding='utf-8')
    try: desk = Path(subprocess.run(['xdg-user-dir', 'DESKTOP'], capture_output=True, text=True).stdout.strip() or Path.home() / 'Desktop')
    except OSError: desk = Path.home() / 'Desktop'
    if desk.is_dir() and desk != Path.home():
        f = desk / 'imagpart-lisp.desktop'; f.write_text(text, encoding='utf-8'); f.chmod(0o755); return 'アプリ一覧とデスクトップ'
    return 'アプリ一覧'

def gui():
    try: import tkinter as tk; from tkinter import ttk, font
    except ImportError:
        print('画面の部品 tkinter がありません。Ubuntu / Debian なら  sudo apt install python3-tk  を実行してください。\nアプリ本体だけをブラウザで開きます。'); open_path(HERE / 'public/index.html'); return
    out = out_dir(); q = queue.Queue(); state = {'p': None, 'it': ITEMS[1], 'img': None}
    root = tk.Tk(); root.title('複素函数の実験室'); h = min(800, root.winfo_screenheight() - 90); root.geometry(f'1060x{h}'); root.minsize(820, 560)
    try: state['icon'] = tk.PhotoImage(file=str(HERE / 'icon.png')); root.iconphoto(True, state['icon'])
    except tk.TclError: pass
    fam = set(font.families()); f = next((x for x in ('Yu Gothic UI', 'Meiryo UI', 'Noto Sans CJK JP', 'Noto Sans JP', 'IPAexGothic', 'Hiragino Sans') if x in fam), None)
    for n in ('TkDefaultFont', 'TkTextFont', 'TkMenuFont', 'TkHeadingFont'):
        font.nametofont(n).configure(size=11, **({'family': f} if f else {}))
    RED, SOFT = '#d93a20', '#fdf0ed'; base = font.nametofont('TkDefaultFont').actual('family')
    st = ttk.Style(); st.theme_use('clam'); st.configure('.', background='white', foreground='#2a1210'); st.configure('Treeview', rowheight=28, fieldbackground=SOFT, background=SOFT, borderwidth=0)
    st.map('Treeview', background=[('selected', RED)], foreground=[('selected', 'white')]); st.configure('Go.TButton', background=RED, foreground='white', padding=(18, 8)); st.map('Go.TButton', background=[('disabled', '#d9c4bf'), ('active', '#b82f18')])
    st.configure('TButton', padding=(12, 8)); root.configure(bg='white')
    tk.Label(root, text='複素函数の実験室', bg=RED, fg='white', font=(base, 20, 'bold'), anchor='w', padx=20, pady=12).pack(fill='x')
    foot = ttk.Frame(root, padding=(16, 8)); foot.pack(side='bottom', fill='x'); body = ttk.Frame(root, padding=16); body.pack(fill='both', expand=True)
    tree = ttk.Treeview(body, show='tree', selectmode='browse'); tree.column('#0', width=250); tree.pack(side='left', fill='y')
    par = ''
    for i, it in enumerate(ITEMS):
        if it[1] is None: par = tree.insert('', 'end', iid=f'g{i}', text=it[0], open=True)
        else: tree.insert(par, 'end', iid=str(i), text=it[0])
    right = ttk.Frame(body, padding=(20, 0, 0, 0)); right.pack(side='left', fill='both', expand=True)
    name = ttk.Label(right, font=(base, 17, 'bold')); name.pack(anchor='w'); desc = ttk.Label(right, wraplength=640, justify='left'); desc.pack(anchor='w', pady=(4, 10))
    bar = ttk.Frame(right); bar.pack(anchor='w'); log = tk.Text(right, height=8, wrap='word', bg='#1c0f0d', fg='#fbeae6', relief='flat', padx=12, pady=10, state='disabled')
    pic = ttk.Label(right, cursor='hand2'); note = ttk.Label(foot, text='')
    right.bind('<Configure>', lambda e: desc.configure(wraplength=max(200, e.width - 30)))
    def write(s, clear=False):
        log.configure(state='normal'); clear and log.delete('1.0', 'end'); log.insert('end', s); log.see('end'); log.configure(state='disabled')
    def picture():
        it = state['it']; p = out / it[5] if it[5] else None
        if p and not p.exists(): p = HERE / 'docs/fig' / it[5]
        if not p or not p.exists(): pic.configure(image=''); state['img'] = None; return
        try:
            im = tk.PhotoImage(file=str(p)); k = max(1, -(-im.width() // max(420, right.winfo_width() - 40)), -(-im.height() // 300)); state['img'] = im.subsample(k); pic.configure(image=state['img']); state['path'] = p
        except tk.TclError: pic.configure(image='')
    def select(_=None):
        s = tree.selection()
        if not s or s[0].startswith('g'): return
        it = state['it'] = ITEMS[int(s[0])]; name.configure(text=it[0]); lack = it[6] and not shutil.which(it[6])
        desc.configure(text=it[1] + (f'\n\n別のソフト {it[6]} が必要ですが、見つかりません。入れてから、もう一度起動してください。' if lack else ''))
        go.configure(text='開く' if it[2] == 'open' else '実行する'); refresh(); picture()
    def refresh():
        it = state['it']; busy = state['p'] is not None; lack = it[6] and not shutil.which(it[6]); need = it[2] == 'py' and state.get('miss')
        go.configure(state='disabled' if (busy and it[2] != 'open') or lack or need else 'normal'); halt.configure(state='normal' if busy else 'disabled')
        note.configure(text='実行中です' if busy else ('計算には、右の部品が必要です。' if state.get('miss') else f'結果の保存先：{out}'))
    def start(cmd, title, then=None):
        write(f'{title}\n', True)
        try: p = subprocess.Popen(cmd, cwd=out, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True, encoding='utf-8', errors='replace', env=env(), **({'creationflags': subprocess.CREATE_NO_WINDOW} if WIN else {'start_new_session': True}))
        except OSError as e: write(f'起動できませんでした：{e}\n'); return
        state['p'] = p; state['stop'] = False; refresh()
        def pump():
            for line in p.stdout:
                if not line.startswith('findfont:'): q.put(line)
            q.put((p.wait(), then))
        threading.Thread(target=pump, daemon=True).start()
    def run():
        it = state['it']
        if it[2] == 'open': return open_path(HERE / it[3])
        start(command(it, out), it[0])
    def kill():
        p = state['p']
        if not p: return
        state['stop'] = True
        if WIN: subprocess.run(['taskkill', '/F', '/T', '/PID', str(p.pid)], capture_output=True, **quiet())
        else:
            import signal
            try: os.killpg(p.pid, signal.SIGTERM)
            except ProcessLookupError: pass
    def deps():
        code = f"import subprocess,sys,venv;venv.create({str(VENV)!r},with_pip=True);sys.exit(subprocess.call([{str(VPY)!r},'-m','pip','install',*{NEED!r}]))"
        start([python() if not VPY.exists() else str(Path(sys.executable)), '-u', '-c', code], '計算用の部品（numpy, matplotlib, scipy）を、このフォルダの .venv に入れます', 'deps')
    def put():
        try: write(f'{shortcut()}に「複素函数の実験室」を置きました。フォルダを移動したら、もう一度押してください。\n', True)
        except Exception as e: write(f'置けませんでした：{e}\n', True)
    def poll():
        try:
            while True:
                m = q.get_nowait()
                if isinstance(m, str): write(m); continue
                state['p'] = None; write('\n' + ('止めました。' if state['stop'] else '終わりました。' if m[0] == 0 else f'失敗しました（終了コード {m[0]}）。') + '\n')
                if m[1] == 'deps': state['miss'] = missing(); state['miss'] or setup.pack_forget()
                refresh(); picture()
        except queue.Empty: pass
        root.after(80, poll)
    go = ttk.Button(bar, style='Go.TButton', command=run); go.pack(side='left'); halt = ttk.Button(bar, text='止める', command=kill); halt.pack(side='left', padx=8)
    pic.pack(side='bottom', anchor='w'); log.pack(fill='both', expand=True, pady=12); pic.bind('<Button-1>', lambda e: state['img'] and open_path(state['path']))
    ttk.Button(foot, text='結果のフォルダ', command=lambda: open_path(out)).pack(side='right'); ttk.Button(foot, text='デスクトップに置く', command=put).pack(side='right', padx=8)
    setup = ttk.Button(foot, text='計算用の部品を入れる', command=deps); state['miss'] = missing()
    if state['miss']: setup.pack(side='right')
    note.pack(side='left', fill='x', expand=True)
    tree.bind('<<TreeviewSelect>>', select); tree.bind('<Double-1>', lambda e: tree.identify_row(e.y).isdigit() and go.instate(['!disabled']) and run()); tree.bind('<Return>', lambda e: go.invoke())
    root.protocol('WM_DELETE_WINDOW', lambda: (kill(), root.destroy()))
    write('左の一覧から選んで、「開く」か「実行する」を押してください。\n'); tree.selection_set('1'); tree.focus('1'); poll(); return root, dict(tree=tree, go=go, halt=halt, log=log, state=state, put=put)
if __name__ == '__main__':
    if '--shortcut' in sys.argv: print(shortcut() + 'に置きました')
    else:
        g = gui()
        if g: g[0].mainloop()
