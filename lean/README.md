# imagpart-lisp の Lean 4 版

[`python/`](../python) の8本のプログラムを Lean 4 に移したものです。ブラウザの「複素函数の実験室」を Lean で動かすサーバーも入っています。
Lean は、プログラムと証明を同じ言語で書けます。そこで、Python 版が乱数で確かめていた代数的な性質は、すべての場合についての**定理**にしました。

外部ライブラリは使いません（Mathlib も不要）。図は、Lean だけで SVG に書き出します。

## 動かす

[elan](https://github.com/leanprover/elan) を入れたあと：

```bash
cd lean
lake build                 # 証明の検査と、全プログラムのコンパイル
lake exe complex_lisp      # 例：図は今いるディレクトリに complex_lisp.svg として出る
```

`lake build` が成功すれば、下の定理はすべて検査済みです。

| Python | Lean | 出力 |
|---|---|---|
| `complex_lisp.py` | `lake exe complex_lisp` | `complex_lisp.svg` |
| `check_lisp.py` | `lake exe check_lisp` | 文字だけ |
| `lisp_dynamics.py` | `lake exe lisp_dynamics` | `lisp_dynamics.svg` |
| `lisp_mandelbrot.py` | `lake exe lisp_mandelbrot` | `lisp_mandelbrot.svg` |
| `lisp_fractal.py` | `lake exe lisp_fractal` | `lisp_fractal.svg` |
| `plane_map.py` | `lake exe plane_map` | `plane_map.svg` |
| `wired.py` | `lake exe wired` | `wired_julia.svg` |
| `learn_wires.py` | `lake exe learn_wires` | 文字だけ |

## web 画面で使う

```bash
cd lean
lake exe lab_server        # ポートを変えるなら lake exe lab_server 8081
```

ブラウザで <http://127.0.0.1:8080/#lisp> を開くと、「複素函数の実験室」が動きます。止めるには Ctrl+C を押します。

- **「Lisp」と「λ項」**は Lean が計算します。公開ページの JavaScript 版と違い、評価も簡約も**多項式の上で**行います。使うのは、下の定理で扱った `ev` と `Lam.beta` そのものです。
- **ほかの3画面**は、`public/index.html` の JavaScript のまま動きます。
- 多項式の上では、アトムの car / cdr もエラーになりません。そのため、S式でない多項式が答えになることがあります。
- 計算は1回ごとに別のプロセスで行い、10 秒で打ち切ります。
- 接続できるのは、サーバーを動かしているパソコンからだけです。
- 文字列の読み込み、通信、画面の表示は、証明の対象ではありません。

GitHub Pages の公開ページでは、Lean 版は動きません。

## 証明したこと

| 主張 | 定理 | 場所（`ImagpartLisp/Theorems/`） |
|---|---|---|
| car(cons(f, g)) = f、cdr(cons(f, g)) = g | `Poly.car_cons`, `Poly.cdr_cons` | `Poly.lean` |
| cons(f,g)(z) = 1 + z(f(z²) + z g(z²)) | `Poly.eval_cons_eq` | 同上 |
| 奇数次・偶数次の項が car・cdr になる | `Poly.eval_car`, `Poly.eval_cdr` | 同上 |
| deg cons(f,g) = max(2 deg f + 1, 2 deg g + 2, 0) | `Poly.deg_cons` | 同上 |
| **読み方は一通り**：異なる S式は異なる多項式 | `coeff_toPoly_inj` | `Tree.lean` |
| 道と指数が1対1に対応する | `exponent_path`, `path_exponent` | 同上 |
| S式の多項式は、道ごとの和に等しい | `byPaths_perm` | 同上 |
| S₁, S₂ の関係式（テープリッツ・クンツ環） | `Op.S₁'_S₁` など, `Op.reassemble` | 同上 |
| 普通の対の上の eval と、多項式の上の eval は一致する | `ev_toPoly` | `Eval.lean` |
| 1歩ずつの機械 `Phi` も一致する | `Machine.Phi_toPoly` | 同上 |
| λ項の β 簡約と、多項式の上の β 簡約は一致する | `Lam.beta_toPoly` | `Lambda.lean` |
| **Lisp on Lisp は、直接の評価と一致する** | `SelfEval.onLisp_correct`, `SelfEval.onLisp_correct_poly` | `SelfEval.lean` |

値についての式は、任意の可換環の任意の点で成り立つ形で述べています。
使っている公理は Lean 標準の3つ（`propext`, `Classical.choice`, `Quot.sound`）だけで、`ImagpartLisp/Theorems.lean` がビルドのたびに確かめます。

### Lisp on Lisp の定理について

`docs/complex-lisp.md` の「残る問い」の1番目、「Lisp on Lisp の一致を、すべてのプログラムについて証明できるか」への答えです。

> どんなプログラム `p` でも、直接評価して値 `v` が得られるなら、Lisp で書いた eval に `p` を渡しても同じ `v` が得られる。

次のことは**述べていません**。

- 直接評価がエラーになる式や、止まらない式を、Lisp on Lisp がどう扱うか。
- 逆向き（Lisp on Lisp が値を返すなら、直接評価も値を返すこと）。

この定理は、Lean の中で組み立てた式 `SelfEval.Names.onLisp` についてのものです。
文字列から読み込んだ式がこれと同じ多項式になることは、`check_lisp` が6つの例で実行して確かめます（構文解析器は証明していません）。

## 構成

| ファイル（`ImagpartLisp/`） | 内容 |
|---|---|
| `Poly.lean` | 多項式：「(指数, 係数)」を指数の順に並べたリスト |
| `Kernel.lean` | 評価器が使う基本操作。多項式 `Poly` と普通の対 `Tree` の2つの実体 |
| `Syntax.lean`, `Eval.lean`, `SelfEval.lean` | 読み書き、eval、Lisp で書いた Lisp |
| `Machine.lean`, `Lambda.lean`, `Ode.lean` | 1歩ずつの機械、λ項、微分方程式 |
| `Complex.lean`, `Roots.lean`, `Wiring.lean` | 数値計算（倍精度） |
| `Png.lean`, `Plot.lean` | 図の書き出し |
| `Web.lean` | web 画面に返す答え（サーバーは `Exe/LabServer.lean`、画面側は Python 版と共通の [`web/lab.js`](../web/lab.js)） |

## Python 版との違い

- **図の形式**：PNG ではなく SVG です。数値は同じ計算ですが、画素の数や点の大きさは違います。
- **eval の `fuel`**：Lean の函数は必ず停止しないといけないので、再帰の深さの上限を引数に足しました。十分大きければ答えは変わりません（`SelfEval.D.complete`）。
- **乱数**：自前の乱数なので、`check_lisp` の「異なる木の数」と `learn_wires` の割合は Python 版と少し違います。
- **多項式の零点**：numpy の固有値計算の代わりに、ラゲール法で1つずつ求めます。深さ5以下の全 S式 458,329 個のうち 9 個は、−1 のすぐ近くで零点が重なるため誤差が大きめ（最大で約 2×10⁻⁴）です。図の1画素（約 0.006）よりは小さい値です。
- **`wired` の c = −1**：32×32 の配線数（509 と 510）と、256×256 の拍数・点灯数が、Python の実行環境によって少し違います。行き先がセルの境目ちょうどに乗り、numpy の丸め方（積和を1度に丸めるかどうか）で隣のセルに分かれるためです。

数値計算と図の部分は証明の対象ではありません。

## AI の使用について

この Lean 版のコード・証明・説明は AI（Claude）が書きました。証明は Lean が機械的に検査していますが、定理の述べ方が意図どおりかは、人による確認が必要です。
