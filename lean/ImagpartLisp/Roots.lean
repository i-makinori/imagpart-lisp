import ImagpartLisp.Complex
/-!
# 実係数の多項式の全零点（ラゲール法）

零点を1つ見つけるごとに割って次数を下げる。最後に、元の多項式の上で仕上げをする。
-/
namespace ImagpartLisp.Roots

/-- ある点での値 p、微分 p'、2階微分の半分 p''/2、丸め誤差の目安。 -/
structure Jet where
  (pr pi dr di fr fi err : Float)

/-- 係数は `a[0] + a[1] z + …`。`i` から下へホーナー法。 -/
def jet (a : FloatArray) (x y ax : Float) : Nat → Float → Float → Float → Float → Float → Float → Float → Jet
  | 0, pr, pi, dr, di, fr, fi, e => ⟨pr, pi, dr, di, fr, fi, e⟩
  | i + 1, pr, pi, dr, di, fr, fi, e =>
    let fr' := x * fr - y * fi + dr
    let fi' := x * fi + y * fr + di
    let dr' := x * dr - y * di + pr
    let di' := x * di + y * dr + pi
    let pr' := x * pr - y * pi + a.get! i
    let pi' := x * pi + y * pr
    jet a x y ax i pr' pi' dr' di' fr' fi' (pr'.abs + pi'.abs + ax * e)

def sqrt (z : Cx) : Cx :=
  let r := z.abs
  let s := ((r + z.re.abs) / 2).sqrt
  if s == 0 then 0
  else if z.re ≥ 0 then ⟨s, z.im / (2 * s)⟩
  else ⟨z.im.abs / (2 * s), if z.im < 0 then -s else s⟩

/-- 次数 `m` の多項式 `a` の零点を `z` から探す。 -/
def laguerre (a : FloatArray) (m : Nat) : Nat → Cx → Cx
  | 0, z => z
  | k + 1, z =>
    let j := jet a z.re z.im z.abs m (a.get! m) 0 0 0 0 0 (a.get! m).abs
    let p : Cx := ⟨j.pr, j.pi⟩
    if p.re.abs + p.im.abs ≤ 1e-16 * j.err then z else
    let g := Cx.mk j.dr j.di / p
    let g2 := g * g
    let h := g2 - (Cx.mk j.fr j.fi / p).scale 2
    let n := m.toFloat
    let s := sqrt ((h.scale n - g2).scale (n - 1))
    let u := g + s
    let v := g - s
    let d := if u.normSq ≥ v.normSq then u else v
    let dz := if d.normSq > 0 then Cx.div ⟨n, 0⟩ d else Cx.polar (1 + z.abs) k.toFloat
    -- 微分が 0 に近い点では歩幅が桁あふれするので、上限を付ける
    let big := 1 + z.abs
    let dz := if dz.abs > big then dz.scale (big / dz.abs) else dz
    -- 10 回に1回は歩幅を変えて、堂々巡りを避ける
    let dz := if k % 10 == 0 then dz.scale 0.6 else dz
    let z' := z - dz
    if dz.normSq ≤ 1e-32 * z'.normSq then z' else laguerre a m k z'

/-- 零点とみなしてよいほど値が小さいか（丸め誤差の目安と比べる）。 -/
def isRoot (a : FloatArray) (m : Nat) (z : Cx) : Bool :=
  let j := jet a z.re z.im z.abs m (a.get! m) 0 0 0 0 0 (a.get! m).abs
  (Cx.mk j.pr j.pi).abs ≤ 1e-13 * j.err

/-- 零点を1つ探す。まれに同じ所を回って収束しないので、そのときは別の点からやり直す。 -/
def find (a : FloatArray) (m : Nat) : Nat → Cx → Cx
  | 0, z => laguerre a m 100 z
  | k + 1, z =>
    let w := laguerre a m 60 z
    if isRoot a m w then w else find a m k (Cx.polar 1 (0.4 + 0.7 * k.toFloat))

/-- 元の多項式の上での仕上げ（ニュートン法を `k` 回）。歩幅が大きすぎるときは動かさない。 -/
def newton (a : FloatArray) (m : Nat) : Nat → Cx → Cx
  | 0, z => z
  | k + 1, z =>
  let j := jet a z.re z.im z.abs m (a.get! m) 0 0 0 0 0 0
  let d : Cx := ⟨j.dr, j.di⟩
  if d.normSq == 0 then z else
  let dz := Cx.mk j.pr j.pi / d
  if dz.normSq < 1e-6 * (1 + z.normSq) then newton a m k (z - dz) else z

/-- 実数の零点 `x` で割る。 -/
def deflate1 (a : FloatArray) (m : Nat) (x : Float) : FloatArray := Id.run do
  let mut b := a
  let mut r := a.get! m
  for k in [0:m] do
    let i := m - 1 - k
    let t := a.get! i
    b := b.set! i r
    r := t + x * r
  return b

/-- 共役な零点の組、つまり `z² - s z + t` で割る。 -/
def deflate2 (a : FloatArray) (m : Nat) (s t : Float) : FloatArray := Id.run do
  let mut b := a
  let mut r₁ := 0.0
  let mut r₂ := 0.0
  for k in [0:m - 1] do
    let i := m - k
    let r := a.get! i + s * r₁ - t * r₂
    b := b.set! (i - 2) r
    r₂ := r₁
    r₁ := r
  return b

/-- 零点ごとに `f` を呼ぶ。`a` は長さ `m+1` 以上、`a[m] ≠ 0`。 -/
@[specialize] partial def fold {σ : Type} (a₀ : FloatArray) (m₀ : Nat) (f : σ → Cx → σ) (init : σ) : σ :=
  go a₀ m₀ init
where
  @[specialize] go (a : FloatArray) (m : Nat) (s : σ) : σ :=
    if m == 0 then s else
    let z := if m == 1 then ⟨-(a.get! 0) / a.get! 1, 0⟩ else find a m 12 0
    if z.im.abs ≤ 1e-7 * (1 + z.re.abs) then
      go (deflate1 a m z.re) (m - 1) (f s ⟨(newton a₀ m₀ 4 ⟨z.re, 0⟩).re, 0⟩)
    else
      let w := newton a₀ m₀ 4 z
      go (deflate2 a m (2 * z.re) z.normSq) (m - 2) (f (f s w) ⟨w.re, -w.im⟩)

end ImagpartLisp.Roots
