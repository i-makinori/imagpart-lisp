# imagpart-lisp

S式の実体が複素函数（整数係数の多項式）である、小さな Lisp です。
それをブラウザで試す「複素函数の実験室」、Python の実装、アナログ回路の模擬、解説が入っています。

名前は、複素数の虚部を返す Common Lisp の函数 `imagpart` から取りました。

**[ブラウザで弄る → https://i-makinori.github.io/imagpart-lisp/](https://i-makinori.github.io/imagpart-lisp/)**

[![実験室の画面](public/screenshot.png)](https://i-makinori.github.io/imagpart-lisp/)

**試作であり、内容は検証中です。** 間違いや似た研究をご存じの方は、Issue で教えてください。

## 実験室（ブラウザ）

[公開ページ](https://i-makinori.github.io/imagpart-lisp/)を開くか、手元の `public/index.html` をブラウザで開くだけです。インストールもサーバーも要りません。
（文字の表示に Google Fonts を読み込みます。通信できないときは、手元のフォントで表示されます。）

「いまの状態のリンクをコピー」で、自分の式や c を、そのまま人に渡せます。

| 画面 | できること |
|---|---|
| 平面を写す | c を選び、LED 盤を1回ずつ写して、ジュリア集合の近似が残る様子を見る |
| Lisp | 式を評価する。Lisp で書いた Lisp でも評価できる |
| λ項 | 1歩ずつ簡約し、停止・収束・振動を見る |
| アナログ回路 | 部品の誤差で、マンデルブロ集合の絵がどう崩れるかを見る |
| 式を当てる | 数列から漸化式の候補を探す |

公開ページの計算は、すべて JavaScript が行います。手元のサーバーを使うと、「Lisp」と「λ項」を、Python か Lean が多項式の上で計算する版も動かせます。画面はどちらも同じです。

```bash
python python/lab_server.py      # Python 版（numpy が必要）  http://127.0.0.1:8000/#lisp
cd lean && lake exe lab_server   # Lean 版（elan が必要）     http://127.0.0.1:8080/#lisp
```

Lean 版の詳しい説明は [lean/README.md](lean/README.md) にあります。

## 読む

- [複素函数でつくる Lisp](docs/complex-lisp.md)：代数的な設計、証明の下書き、ソースコードの解説
- [議事録（PDF）](docs/gijiroku.pdf)：この試作に至るまでの議論の要約。出典は [docs/README.md](docs/README.md)

## デスクトップ用ランチャー

下の Python プログラムを、一覧から選んで実行できます。

| 環境 | 始め方 |
|---|---|
| Linux | `./start-linux.sh`（画面の部品が無いときは `sudo apt install python3-tk`） |
| Windows | `start-windows.bat` をダブルクリック（Python 3 が必要。**未確認**） |

「計算用の部品を入れる」は、numpy・matplotlib・scipy をこのフォルダの `.venv` に入れます。

## プログラム

| ファイル | 内容 |
|---|---|
| `python/complex_lisp.py` | 多項式そのものの上で動く Lisp と、Lisp で書いた Lisp |
| `python/check_lisp.py` | 代数的な性質と、Lisp on Lisp の一致の検査 |
| `python/lisp_mandelbrot.py` | cons の意味を変えて得るマンデルブロ集合 |
| `python/lisp_dynamics.py` | Lisp とλ項の計算を、力学系の軌道として描く（約1分） |
| `python/lisp_fractal.py` | S式の多項式の零点（約1分） |
| `python/plane_map.py`、`wired.py`、`learn_wires.py` | 平面をまるごと写す、配線だけの回路、配線の学習 |
| `python/lab_server.py` | 実験室の Lisp とλ項を Python で計算するサーバー |
| `circuit/spice_mandel.py` | マンデルブロ集合を描くアナログ回路（要 ngspice。`test` か `image 32` を付ける） |
| `circuit/mandel_1pixel.cir` | 3点分のネットリスト（`ngspice -b mandel_1pixel.cir`） |
| `circuit/guess_eq.py` | 回路の電圧の列から、元の式を提案する（要 ngspice） |
| `circuit/analog_sim.py` | 部品の誤差だけの簡易模擬 |
| `proof/mandel.v` | c = −1 がマンデルブロ集合に属することの Coq の証明 |

```bash
pip install numpy matplotlib scipy
cd python && python complex_lisp.py
```

![Lisp on Lisp の値と、函数としての姿](docs/fig/complex_lisp.png)

## しくみ

S式を、整数係数の多項式で表します。nil は 0、n 番目のアトムは nz、対は次の式です。

$$\mathrm{cons}(f,g)(z)=1+z\bigl(f(z^2)+z\,g(z^2)\bigr)$$

(h(z) − 1)/z の偶部が car、奇部が cdr になります。詳しくは[解説](docs/complex-lisp.md)にあります。

## 公開のしくみ

公開ページに載るのは `public/` の中だけです。`main` に push すると、`.github/workflows/pages.yml` が `public/` を GitHub Pages に送ります。
公開ページからほかのファイルへは、`../` ではなく GitHub の URL でリンクしてください（`public/` の外は公開ページに存在しません）。

## 知っておいてほしいこと

- 実験室の Lisp は、実行を普通の対のデータ構造で行い、多項式と値は上の定義式から計算して表示しています。
- LED 盤は、行き先を一番近い LED に丸めた近似です。
- アナログ回路の画面は部品の誤差だけの簡易模擬で、応答の遅れや発振は含みません。
- 「規則を提案しません」は、用意した候補の中に見つからないという意味で、ランダムである証明ではありません。
- SPICE の部品は簡易モデルで、比較器やクロックは理想素子です。このままでは製造に回せません。
- Lisp on Lisp が直接の評価と一致することは、6つの例で確かめただけです。一般の証明はありません。

## AI の使用について

コードと説明文は、AI（Claude）との対話で作りました。着想と方向づけはリポジトリの作者によるものです。内容は検証中です。
