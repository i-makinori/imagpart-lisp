"""計算を、正則函数の空間の力学系として定義する。出力: lisp_dynamics.png （complex_lisp.py と同じ場所に置く）
差分系: h(t+dt) = Phi(h(t))           Phi は1ステップの計算
微分系: u' = 2k a(t)(Phi([w]) - u),  w' = 2k (1-a(t))([u] - w)    [.] は係数を最も近い整数に丸める
        a(t) は各周期 dt の前半で 1、後半で 0。t = n dt で [w] が差分系の h(n dt) と一致する。
"""
from complex_lisp import *
# ================= A. Pure Lisp の機械（状態も1つのS式 = 1つの函数） =================
for s in 'E V kcond k1 k2a k2b karg'.split(): num(s)
class Machine:
    """状態 (E e a . k): 式 e を環境 a で評価中 / (V v . k): 値 v を続き k に渡す"""
    def __init__(s, K):
        s.K = K; s.S = {n: K.atom_n(num(n)) for n in names[1:]}
    def L(s, *x):                     # 最後の要素を尾にするリスト
        r = x[-1]
        for y in reversed(x[:-1]): r = s.K.cons(y, r)
        return r
    def look(s, x, a):
        K = s.K
        while not K.eq(K.car(K.car(a)), x): a = K.cdr(a)
        return K.cdr(K.car(a))
    def start(s, e): return s.L(s.S['E'], e, s.K.NIL, s.K.NIL)
    def Phi(s, h):
        K = s.K; S = s.S; L = s.L; car, cdr, eq = K.car, K.cdr, K.eq
        if eq(car(h), S['E']):
            e = car(cdr(h)); a = car(cdr(cdr(h))); k = cdr(cdr(cdr(h))); E = S['E']; V = S['V']
            if K.atom(e): return L(V, s.look(e, a), k)
            f = car(e); r = cdr(e)
            if K.atom(f):
                if eq(f, S['quote']): return L(V, car(r), k)
                if eq(f, S['cond']): return L(E, car(car(r)), a, L(L(S['kcond'], r, a), k))
                if any(eq(f, S[p]) for p in ('atom', 'car', 'cdr')): return L(E, car(r), a, L(L(S['k1'], f), k))
                if eq(f, S['cons']) or eq(f, S['eq']): return L(E, car(r), a, L(L(S['k2a'], f, car(cdr(r)), a), k))
                return L(E, K.cons(s.look(f, a), r), a, k)
            if eq(car(f), S['label']): return L(E, K.cons(car(cdr(cdr(f))), r), L(L(car(cdr(f)), f), a), k)
            ps = car(cdr(f)); body = car(cdr(cdr(f)))
            if K.atom(ps): return L(E, body, a, k)
            return L(E, car(r), a, L(L(S['karg'], ps, cdr(r), a, body, a), k))
        v = car(cdr(h)); k = cdr(cdr(h)); E = S['E']; V = S['V']
        if K.atom(k): return h                                   # 停止 = 不動点
        fr = car(k); k = cdr(k); t = car(fr); q = cdr(fr)
        if eq(t, S['kcond']):
            r = car(q); a = cdr(q)
            if eq(v, K.NIL): r = cdr(r); return L(E, car(car(r)), a, L(L(S['kcond'], r, a), k))
            return L(E, car(cdr(car(r))), a, k)
        if eq(t, S['k1']):
            if eq(q, S['atom']): return L(V, S['t'] if K.atom(v) else K.NIL, k)
            return L(V, car(v) if eq(q, S['car']) else cdr(v), k)
        if eq(t, S['k2a']): return L(E, car(cdr(q)), cdr(cdr(q)), L(L(S['k2b'], car(q), v), k))
        if eq(t, S['k2b']):
            if eq(car(q), S['cons']): return L(V, K.cons(cdr(q), v), k)
            return L(V, S['t'] if eq(cdr(q), v) else K.NIL, k)
        ps = car(q); r = car(cdr(q)); a = car(cdr(cdr(q))); body = car(cdr(cdr(cdr(q)))); new = cdr(cdr(cdr(cdr(q))))
        new = L(L(car(ps), v), new); ps = cdr(ps)
        if K.atom(ps): return L(E, body, new, k)
        return L(E, car(r), a, L(L(S['karg'], ps, cdr(r), a, body, new), k))
    def orbit(s, e):
        h = s.start(e); o = [h]
        while True:
            g = s.Phi(h)
            if g == h: return o
            o.append(g); h = g
def at(h, z):                       # 多項式の値（|z|<1 なので高次は無視できる）
    return sum(c*z**k for k, c in h.items() if k < 3000)
def at_pair(h, z, memo):            # 同じ函数を定義式 1+z(f(z^2)+z g(z^2)) の再帰で評価
    if not isinstance(h, tuple): return h*z
    if abs(z) < 1e-18: return 1
    key = (id(h), z)
    if key not in memo: memo[key] = 1+z*at_pair(h[0], z*z, memo)+z*z*at_pair(h[1], z*z, memo)
    return memo[key]
# ================= B. λ項（ド・ブラウン指数） =================
#   変数 n : (n+1) z      適用 f g : 1 + z f(z^2) + z^2 g(z^2)      抽象 λ.b : 2 + z b(z^2)
def var(n): return {1: n+1}
def app(f, g): return Poly.cons(f, g)
def lam(b): return {0: 2, **{2*e+1: c for e, c in b.items()}}
tag = lambda h: h.get(0, 0); fst = Poly.car; snd = Poly.cdr
def shift(h, d, c=0):
    if tag(h) == 0: n = h[1]-1; return var(n+d) if n >= c else h
    return app(shift(fst(h), d, c), shift(snd(h), d, c)) if tag(h) == 1 else lam(shift(fst(h), d, c+1))
def subst(h, s, j=0):               # 変数 j を s に置き換え、外側の番号を1つ詰める
    if tag(h) == 0: n = h[1]-1; return shift(s, j) if n == j else (var(n-1) if n > j else h)
    return app(subst(fst(h), s, j), subst(snd(h), s, j)) if tag(h) == 1 else lam(subst(fst(h), s, j+1))
def beta(h):                        # 最左最外の1ステップ。正規形なら h 自身
    if tag(h) == 0: return h
    if tag(h) == 2: return lam(beta(fst(h)))
    f, g = fst(h), snd(h)
    if tag(f) == 2: return subst(fst(f), g)
    f2 = beta(f)
    return app(f2, g) if f2 != f else app(f, beta(g))
def A(*x):
    r = x[0]
    for y in x[1:]: r = app(r, y)
    return r
def lshow(h):
    return str(h[1]-1) if tag(h) == 0 else '(%s %s)' % (lshow(fst(h)), lshow(snd(h))) if tag(h) == 1 else 'λ'+lshow(fst(h))
v = var; two = lam(lam(A(v(1), A(v(1), v(0))))); plus = lam(lam(lam(lam(A(v(3), v(1), A(v(2), v(1), v(0)))))))
half = lam(A(v(1), A(v(0), v(0)))); Y = lam(A(half, half)); w2 = lam(A(v(0), v(0))); M3 = lam(lam(A(v(0), v(1), v(0))))
TERMS = [('2 + 2（停止する）', A(plus, two, two)), ('Y f（止まらないが収束）', A(Y, v(0))), ('Ω（止まらず動かない）', A(w2, w2)), ('M a M（振動する）', A(M3, v(0), M3))]
def run(h, n):
    o = [h]
    for _ in range(n): o.append(beta(o[-1]))
    return o
# ================= C. 微分方程式としての数値積分（RK4） =================
def ode(h0, periods, k=8., m=64, Phi=beta):
    rd = lambda u: {e: int(round(c)) for e, c in u.items() if round(c)}
    def relax(x, target):           # x' = 2k(target - x) を半周期。目標は半周期の間一定
        ks = set(x) | set(target); d = 1/m; out = []
        X = {e: float(x.get(e, 0)) for e in ks}
        for _ in range(m//2):
            for e in ks:
                T = target.get(e, 0); f = lambda y: 2*k*(T-y); y = X[e]
                a = f(y); b = f(y+d/2*a); c = f(y+d/2*b); q = f(y+d*c); X[e] = y+d/6*(a+2*b+2*c+q)
            out.append(dict(X))
        return X, out
    u = dict(h0); w = dict(h0); path = []; states = [rd(w)]
    for _ in range(periods):
        u, o1 = relax(u, Phi(rd(w))); path += o1
        w, o2 = relax(w, rd(u)); path += [u]*len(o2); states.append(rd(w))
    return path, states

def main():
    z0 = .72*np.exp(1j*1.1); L1 = on_lisp(PROG)
    t = time.time(); P0 = Machine(Poly).orbit(build(PROG, Poly)); print('Lisp: steps', len(P0)-1, show(Poly.car(Poly.cdr(P0[-1])), Poly))
    Q = Machine(Pair).orbit(build(L1, Pair)); print('Lisp on Lisp: steps', len(Q)-1, show(Q[-1][1][0], Pair)); memo = {}
    tr = np.array([at_pair(h, z0, memo) for h in Q])
    t = time.time(); P = Machine(Poly).orbit(build(L1, Poly)); tp = np.array([at(h, z0) for h in P])
    print('多項式だけで実行: steps', len(P)-1, show(Poly.car(Poly.cdr(P[-1])), Poly), 'terms max', max(map(len, P)), '%.0fs' % (time.time()-t), ' 軌道の差', abs(tp-tr).max(), flush=True)
    res = {}
    for n, h in TERMS:
        o = run(h, 40); res[n] = np.array([at(x, z0) for x in o]); st = next((i for i in range(40) if o[i+1] == o[i]), None)
        print(n, lshow(h), '| 不動点に入る時刻', st, '|', lshow(o[4])[:70])
        if n[0] == '2': N = st; assert o[-1] == lam(lam(A(v(1), A(v(1), A(v(1), A(v(1), v(0)))))))
        if n[0] == 'Y':
            Lz = lambda z: 1 if abs(z) < 1e-18 else 1+z**3+z*z*Lz(z*z)
            print('   t→∞ の極限 L(z)=1+z^3+z^2 L(z^2) との差:', [float('%.1e' % abs(at(o[i], z0)-Lz(z0))) for i in (4, 6, 8, 10, 40)])
        if n[0] == 'M': assert o[0] == o[2] != o[1]
    path, states = ode(TERMS[0][1], N+2); ref = run(TERMS[0][1], N+2)
    print('微分方程式と差分方程式の一致:', states == ref, '（', len(ref), '時点 ）')
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']; W = 'w'
    fig, ax = plt.subplots(1, 3, figsize=(21, 7), facecolor='#0b0d12')
    a = ax[0]; a.plot(tr.real, tr.imag, '-', lw=.25, color='#6f86a8', alpha=.6); s = a.scatter(tr.real, tr.imag, c=np.arange(len(tr)), s=5, cmap='viridis')
    a.plot(tr[0].real, tr[0].imag, 'o', ms=11, color='#4db8ff', mec=W); a.plot(tr[-1].real, tr[-1].imag, '*', ms=20, color='#ff5a4d', mec=W)
    a.annotate('開始', (tr[0].real, tr[0].imag), xytext=(12, -16), textcoords='offset points', color=W, fontsize=13); a.annotate('停止：(a b c d)', (tr[-1].real, tr[-1].imag), xytext=(12, 10), textcoords='offset points', color=W, fontsize=13)
    a.set_title('Lisp on Lisp の状態の軌道（%d ステップ）' % (len(tr)-1), color=W, fontsize=14); b = fig.colorbar(s, ax=a, fraction=.04); b.set_label('時刻 t / δt', color='#ccc'); b.ax.tick_params(colors='#999')
    cs = ['#ff9f43', '#4db8ff', '#c9c9c9', '#ff5a8a']
    for (n, o), c in zip(res.items(), cs):
        ax[1].plot(o.real, o.imag, '-o', ms=5, lw=1, color=c, label=n); ax[1].plot(o[-1].real, o[-1].imag, '*', ms=15, color=c, mec=W)
        ax[2].plot(np.arange(16), abs(o[:16]), 'o', ms=6, color=c, label=n) if n[0] == '2' else ax[2].plot(np.arange(16), abs(o[:16]), '--o', ms=4, lw=.7, color=c, label=n)
    ax[2].plot(np.arange(1, len(path)+1)/64, [abs(at(p, z0)) for p in path], '-', lw=1.6, color=cs[0], label='2 + 2 の微分方程式の解')
    ax[1].set_title('λ項の軌道（1点 z0 での値）', color=W, fontsize=14); ax[2].set_title('時間変化 |h(z0)|', color=W, fontsize=14); ax[2].set_xlabel('時刻 t / δt', color='#ccc')
    for q in ax: q.set_facecolor('k'); q.tick_params(colors='#999')
    for q in ax[1:]: q.legend(facecolor='#111', labelcolor=W, fontsize=11)
    plt.tight_layout(); plt.savefig('lisp_dynamics.png', dpi=88, facecolor=fig.get_facecolor())
if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
