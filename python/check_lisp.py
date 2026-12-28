"""complex_lisp.py の代数的性質と、Lisp on Lisp の一致を検査する"""
import random, sys, threading, time
from fractions import Fraction as Q
from complex_lisp import *
r = random.Random(0); P = Poly
def tree(d): return r.randint(0, 9) if d == 0 or r.random() < .25 else (tree(d-1), tree(d-1))
def emb(t): return P.cons(emb(t[0]), emb(t[1])) if isinstance(t, tuple) else ({} if t == 0 else P.atom_n(t))
def at(h, z): return sum(c*z**e for e, c in h.items())
def exponent(w):                      # 道 w (1=car, 2=cdr, 根に近い方が先) の指数
    e = 0
    for d in reversed(w): e = 2*e+d
    return e
def by_paths(t, w=()):                # 道ごとの和: cons は z^e(w)、アトム n は n z^e(w1)
    if not isinstance(t, tuple): return {exponent(w+(1,)): t} if t else {}
    return {exponent(w): 1, **by_paths(t[0], w+(1,)), **by_paths(t[1], w+(2,))}
def laws(N=20000):
    ts = [tree(6) for _ in range(N)]; hs = [emb(t) for t in ts]
    for i in range(0, N, 2):
        f, g = hs[i], hs[i+1]; h = P.cons(f, g); z = Q(r.randint(-9, 9), 10)
        assert P.car(h) == f and P.cdr(h) == g and not P.atom(h)
        assert at(h, z) == 1+z*(at(f, z*z)+z*at(g, z*z))                      # 定義式（有理数で厳密に）
        k = lambda w: (at(h, w)-1)/w
        if z: assert (k(z)+k(-z))/2 == at(f, z*z) and (k(z)-k(-z))/(2*z) == at(g, z*z)
        deg = lambda p: max(p, default=-1); assert deg(f) < deg(h) and deg(g) < deg(h)
    assert all(by_paths(t) == h for t, h in zip(ts, hs))
    A = {}
    for t, h in zip(ts, hs): assert A.setdefault(frozenset(h.items()), t) == t  # 単射
    print('代数法則: 木', N, '個、異なる木', len(A), '個、反例なし')
    ex = {exponent(w) for L in range(11) for w in __import__('itertools').product((1, 2), repeat=L)}
    assert ex == set(range(2**11-1)); print('道と指数: 長さ10以下の道 2047 本が 0..2046 と1対1')
TESTS = {'append': PROG, 'reverse': parse("((label rev (lambda (x y) (cond ((atom x) y) ('t (rev (cdr x) (cons (car x) y)))))) '(a b c d) 'nil)"),
 'self-pair': parse("((lambda (x) (cons x x)) '(a b))"), 'quine': parse("((lambda (x) (cons x (cons (cons 'quote (cons x 'nil)) 'nil))) '(lambda (x) (cons x (cons (cons 'quote (cons x 'nil)) 'nil))))"),
 'equal': parse("((label same (lambda (x y) (cond ((atom x) (eq x y)) ((atom y) 'nil) ((same (car x) (car y)) (same (cdr x) (cdr y))) ('t 'nil)))) '(a (b c)) '(a (b c)))"),
 'dynamic': parse("((lambda (x) ((lambda (f) ((lambda (x) (f 'nil)) 'b)) '(lambda (u) x))) 'a)")}
def main():
    laws()
    for n, p in TESTS.items():
        e0 = build(p, P); M0 = Lisp(P); v0 = M0.ev(e0, P.NIL); e1 = build(on_lisp(p), P); t = time.time(); M1 = Lisp(P); v1 = M1.ev(e1, P.NIL)
        assert v0 == v1; w = Lisp(Pair).ev(build(p, Pair), 0); assert show(w, Pair) == show(v0, P)
        print(f'{n:10} 答え {show(v0, P)[:60]:60} 歩数 {M0.steps} -> {M1.steps}  項数 {len(e0)} -> {len(e1)}  次数の桁 {len(str(max(e0)))} -> {len(str(max(e1)))}  {time.time()-t:.1f}s')
    assert Lisp(P).ev(build(TESTS['quine'], P), P.NIL) == build(TESTS['quine'], P); print('quine の値は、その式自身と同じ多項式')
    print('次数', max(build(PROG, P)), max(build(on_lisp(PROG), P))); print('例', sorted(build(parse('(a (b c))'), P).items()), names[11:])
if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
