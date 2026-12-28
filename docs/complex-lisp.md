# 複素函数でつくる Lisp

> 試作の解説です。証明は下書きで、人による確認はこれからです。コードと文章は AI（Claude）との対話で作りました。

この Lisp では、データもプログラムも、すべて**整数係数の多項式** h(z) です。リストの組み立てと分解は、多項式を複素函数と見たときの「偶部と奇部に分ける」操作になります。

- **表せること**：アトムと対からなる S式のすべて。異なる S式は、必ず異なる多項式になります。
- **動くこと**：quote、atom、eq、car、cdr、cons、cond、lambda、label を持つ Pure Lisp と、その Lisp で書いた Lisp。
- **まだできていないこと**：評価（eval）を、足し算や合成のような函数の自然な操作として書くこと。いまの eval は、多項式を car と cdr でほどきながら場合分けで進みます。

以下、2つの多項式から1つを作る cons を設計の中心に置き、代数、作用素、ソースコードの順に説明します。

## 代数的設計

### S式の集合

アトムに 0, 1, 2, … の番号を付けます。0 番が nil です。S式の集合 S を、次の2つで作れる多項式の全体とします。

```math
\mathrm{atom}_n = n\,z \quad (n\ge 0),\qquad \mathrm{nil}=0
```

```math
\mathrm{cons}(f,g)(z) = 1 + z\bigl(f(z^2) + z\,g(z^2)\bigr)
```

括弧の中の f(z²) には偶数次の項だけ、z g(z²) には奇数次の項だけが現れます。だから2つを足しても混ざりません。先頭の 1 は「これは対である」という札です。

### 判定と分解

```math
h(0)=0 \iff h \text{ is an atom},\qquad h(0)=1 \iff h \text{ is a pair}
```

対 h に対して k(z) = (h(z) − 1) / z と置くと、偶部が car、奇部が cdr です。

```math
\mathrm{car}(h)(z^2)=\frac{k(z)+k(-z)}{2},\qquad
\mathrm{cdr}(h)(z^2)=\frac{k(z)-k(-z)}{2z}
```

右辺は z を −z に替えても変わらないので、z² の函数です。平方根の枝を選ぶ必要はありません。

### 例

a を 14 番、b を 13 番のアトムとします。

| S式 | 多項式 |
| --- | --- |
| () | 0 |
| (()) | 1 |
| ((())) | 1 + z |
| (() ()) | 1 + z² |
| (a b) | 1 + z² + 14z³ + 13z⁸ |

### 定理：S式の読み方は一通り

S の元は、アトムか、cons(f, g) の形かのどちらか一方だけで、後者なら f と g は1組に決まります。したがって S は、アトムを葉とする二分木の全体と同じものです（自由マグマ）。

1. **アトムと対は重ならない。** z = 0 での値が 0 と 1 で違います。
2. **cons は単射。** cons(f, g) = cons(f′, g′) なら、1 を引いて z で割った後の偶部と奇部がそれぞれ等しいので、f = f′、g = g′ です。
3. **分解は必ず終わる。** 0 の次数を −1 と決めると、次の式から、f と g の次数は h より真に小さくなります。

```math
\deg\,\mathrm{cons}(f,g)=\max(2\deg f+1,\;2\deg g+2,\;0)
```

3 により次数についての帰納法が使え、1 と 2 から一意性が従います。∎

## 作用素から見た設計

cons の中身を、2つの線形な作用素に分けます。

```math
(S_1 f)(z)=z\,f(z^2),\qquad (S_2 f)(z)=z^2 f(z^2),\qquad \mathrm{cons}(f,g)=1+S_1f+S_2g
```

指数で見ると、S₁ は e を 2e + 1 に、S₂ は e を 2e + 2 に送ります。

![木の中の場所と、z の指数の対応（深さ2まで）](fig/tree_exponents.svg)

根から場所までの道を、1（car）と 2（cdr）の列で書きます。0 から始めて、上の規則を道の最後の文字から順に当てはめ、指数を1つ割り当てます。たとえば car の cdr（道 12）は、0 → 2 → 5 で z⁵ です。すると、**すべての道と、0 以上のすべての整数が、過不足なく1対1に対応します**（全単射2進法）。

すると、S式の多項式は、道ごとの和として一気に書けます。

- 道 w の場所が対なら、z の e(w) 乗を1つ足す。
- 道 w の場所がアトム n なら、z の e(w1) 乗を n 個足す。w1 は、w の先でもう一度 car へ進んだ道です。

リスト (a b c d) の多項式も、ここから読めます。k 番目の対は指数 2ᵏ − 2 に、k 番目の要素は指数 5·2ᵏ⁻¹ − 2 に現れます。

```math
1+z^2+14z^3+z^6+13z^8+z^{14}+12z^{18}+11z^{38}
```

### 満たす関係式

円板上の函数の空間（ハーディ空間 H²）で、zᵉ の全体を正規直交基底とします。S₁ と S₂ は長さを変えない作用素で、随伴 S₁\*、S₂\* がちょうど car と cdr になります。

```math
S_i^{*}S_j=\delta_{ij},\qquad S_1S_1^{*}+S_2S_2^{*}=1-P_0,\qquad P_0h=h(0)
```

- 左の式は「組み立ててから分解すると元に戻る」です。
- 右の式は「分解してから組み立てると、札の h(0) だけが欠ける」です。cons が 1 を足し直すのは、この欠けを埋めるためです。

この関係式は、作用素環論で**テープリッツ・クンツ環**と呼ばれるものと同じです。二分木の数学と、この環の標準的な表現（フォック空間）が、同じ形をしているためです。

## ソースコード

コードは Python です。全体は [`python/complex_lisp.py`](../python/complex_lisp.py) にあり、ここでは要所をそのまま載せます。

### 基本操作

多項式は、指数から係数への辞書で持ちます。`{0: 1, 2: 1}` は 1 + z² です。0 の係数は書かないので、nil は空の辞書です。

```python
class Poly:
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
    def car(h): return {(e-1)//2: c for e, c in h.items() if e and e % 2 == 1}
    @staticmethod
    def cdr(h): return {(e-2)//2: c for e, c in h.items() if e and e % 2 == 0}
    @staticmethod
    def eq(f, g): return Poly.atom(f) and Poly.atom(g) and f == g
```

| コード | 数学 |
| --- | --- |
| `2*e+1` と `2*e+2` | S₁ と S₂ |
| `{0: 1}` | 対の札 1 |
| `(e-1)//2` と奇数の選別 | S₁\*（k の偶部） |
| `(e-2)//2` と偶数の選別 | S₂\*（k の奇部） |
| `h.get(0, 0) == 0` | h(0) = 0 |

`eq` が真になるのは、両方がアトムで、かつ同じときだけです。

### 読み込み

文字列は `parse` で入れ子のリストになり、`build` で多項式になります。`K` には `Poly` か、照合用の普通の対 `Pair` が入ります。**評価器は K の中身を知りません**。

```python
def build(x, K):
    if isinstance(x, str): return K.NIL if x == 'nil' else K.atom_n(num(x))
    r = K.NIL
    for y in reversed(x): r = K.cons(build(y, K), r)
    return r
```

### eval

式 e と環境 a を受け取ります。環境も多項式で、（名前 . 値）を並べたリストです。変数は先頭から探します。

```python
def look(s, x, a):
    K = s.K
    while not K.atom(a):
        p = K.car(a)
        if K.eq(K.car(p), x): return K.cdr(p)
        a = K.cdr(a)
    raise NameError(show(x, K))
```

本体は、式の先頭 f を見て分かれます。

```python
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
```

| 式の形 | すること |
| --- | --- |
| アトム | 環境から値を探す |
| (quote x) | x をそのまま返す |
| (cond (p e) …) | p が nil でない最初の e を評価する |
| (atom x)、(car x) など | 引数を評価し、基本操作を1回使う |
| (名前 …) | 名前の値に置き換えて、もう一度 |
| ((label 名前 函数) …) | 名前を環境に足し、再帰できるようにする |
| ((lambda (x …) 本体) …) | 引数を環境に足し、本体を評価する |

最後に評価する式では、自分を呼び直さず `continue` で繰り返します。そのため、末尾の再帰は Python の呼び出しの深さを使いません。

使うときに気をつける点が2つあります。

- **変数は動的に決まります。** 函数の中の自由な変数には、定義した場所ではなく、呼び出した時点の値が入ります。
- **nil も t も、書くときは引用が要ります。** `'nil` と書かないと、変数として探しに行きます。

## Lisp on Lisp

評価器を Lisp 自身で書くと、それも S式なので、1つの多項式になります。必要な函数は4つです。

```lisp
look  = (lambda (x y) (cond ((eq (car (car y)) x) (cdr (car y)))
                            ('t (look x (cdr y)))))

evcon = (lambda (c a) (cond ((eq (eval (car (car c)) a) 'nil) (evcon (cdr c) a))
                            ('t (eval (car (cdr (car c))) a))))

bind  = (lambda (p r a b) (cond ((atom p) b)
          ('t (bind (cdr p) (cdr r) a (cons (cons (car p) (eval (car r) a)) b)))))

eval  = (lambda (e a) (cond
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
      (eval (cons (car (cdr (cdr (car e)))) (cdr e))
            (cons (cons (car (cdr (car e))) (car e)) a)))
   ((eq (car (car e)) 'lambda)
      (eval (car (cdr (cdr (car e)))) (bind (car (cdr (car e))) (cdr e) a a)))))
```

`look` は変数を探し、`evcon` は cond を進め、`bind` は引数を環境に足します。

4つは互いを呼び合うので、1つの lambda の引数として同時に渡します。変数が動的に決まるため、これだけで互いの名前が見えます。

```python
def on_lisp(prog):
    return [['lambda', list(DEFS), ['eval', ['quote', prog], ['quote', 'nil']]]] \
         + [['quote', parse(d)] for d in DEFS.values()]
```

### 実行結果

6つのプログラムで、直接評価した答えと、Lisp の上の Lisp で評価した答えが、**多項式として完全に一致**しました。

| プログラム | 答え | 直接の歩数 | Lisp on Lisp の歩数 |
| --- | --- | --: | --: |
| (a b) と (c d) をつなぐ | (a b c d) | 34 | 1,279 |
| (a b c d) を逆順にする | (d c b a) | 60 | 2,353 |
| (a b) を自分と対にする | ((a b) a b) | 5 | 158 |
| 自分自身を答える式 | 式そのもの | 11 | 335 |
| 2つの木が等しいか調べる | t | 110 | 4,278 |
| 動的な変数を確かめる | b | 10 | 393 |

- 歩数は、おおむね30倍から40倍になります。
- 4番目は**クワイン**です。値が、プログラムと同じ多項式になります。
- 6番目は、変数が静的に決まる Lisp なら a になる式です。b になることで、動的であると分かります。

「つなぐ」プログラムを Lisp on Lisp に包んだ多項式は、項が695個、次数が **160,369,192,366** です。項が少なく次数が巨大なので、係数を全部並べた配列では持てません。辞書で持つのはこのためです。

## 函数にして得られるもの

整数で番号を付ける方法（ゲーデル数）でも、S式は数にできます。函数にすると、**近さ**と**極限**が使えるようになります。

### 似た木は、近い函数になる

2つの木が根から深さ d 未満まで同じなら、多項式の係数は指数 2ᵈ − 2 まで一致します。アトムの番号が M 以下（M ≥ 1）なら、円板 |z| ≤ r < 1 の上で、差は次のように抑えられます。

```math
|h(z)-h'(z)|\;\le\; M\,\frac{r^{\,2^d-1}}{1-r}
```

指数の肩に 2ᵈ があるので、深さが1増えるごとに差は急激に縮みます。

### 無限のリストも函数になる

nil が無限に続くリストは、h = cons(nil, h) を満たします。

```math
h(z)=1+z^2h(z^2)=1+z^2+z^6+z^{14}+z^{30}+\cdots
```

この函数は単位円板の内側で正則です。ところが、指数の間隔が倍々に開くため（アダマールの間隙定理）、単位円のどの点を越えても外へ延長できません。有限のリストは全平面で定義され、このリストは円周で止まります。

### 1つの複素数に閉じ込める

z₀ = 0.72 e^{1.1i} とします。リンデマンの定理により、z₀ は**超越数**、つまり 0 でない整数係数の多項式の根にはならない数です。

2つの異なる S式が同じ値 h(z₀) を持つなら、その差は z₀ を根に持つ整数係数の多項式になり、矛盾します。したがって、**異なる有限の S式は、必ず異なる複素数に写ります**。

(a b c d) の値は約 −5.085 + 0.217i です。ただし、S式を取り戻すには値を十分な桁まで知る必要があり、この4桁からは復元できません。

## 確かめたことと、残る問い

| 主張 | 根拠 |
| --- | --- |
| car(cons(f, g)) = f、cdr(cons(f, g)) = g | 証明あり。乱数で作った木 20,000 個でも反例なし |
| 偶部・奇部の式が car・cdr と一致する | 証明あり。有理数の点で誤差なしに検査 |
| 異なる S式は異なる多項式になる | 証明あり。上の木のうち異なる 14,070 個で検査 |
| 道と指数が1対1に対応する | 長さ10以下の道 2,047 本を全数検査 |
| Lisp on Lisp が直接の評価と一致する | **6つのプログラムで確認しただけ。一般の証明はない** |

検査は [`python/check_lisp.py`](../python/check_lisp.py) で再現できます。

### 限界

- **S は足し算でも掛け算でも閉じていません。** たとえば 1 + 1 = 2 は、どの S式でもありません。環としての構造は、S の外側にあります。
- **対を1つ作るたびに、中身をすべて写します。** 木を共有できないので、普通の Lisp より遅くなります。Lisp を3段重ねた計算は、多項式のままでは9分以内に終わりませんでした。
- **car と cdr は線形ですが、eval は線形ではありません。** 判定 atom と eq で枝分かれするためです。

### 残る問い

1. Lisp on Lisp の一致を、すべてのプログラムについて証明できるか。形式化するなら、最初の目標は「読み方は一通り」の定理です。
2. eval を、係数をほどかずに、函数への操作として直接書けるか。
3. 先行研究はあるか。二分木とテープリッツ・クンツ環の対応は知られた数学で、この符号化の新しさは調べていません。
