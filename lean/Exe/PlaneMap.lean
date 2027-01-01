import ImagpartLisp
/-!
平面をまるごと写す。出力: plane_map.svg
上: 場 Z(c) -> Z(c)^2 + c   下: 絵 g(z) -> g(z^2+c0)（絵の引き戻しだけ。画素の絵を補間で読み直す）
-/
open ImagpartLisp

def W : Nat := 700
/-- 表示の1辺。 -/
def S : Nat := 350

def field (steps : Nat) : Image := render S S fun i j => Id.run do
  let c : Cx := ⟨linspace (-2.1) 0.9 S i, linspace (-1.5) 1.5 S j⟩
  let mut z : Cx := 0
  for _ in [0:steps] do
    z := z * z + c
    let m := z.abs
    if m > 1e6 then z := z.scale (1e6 / m)
  return hsv (z.arg / (2 * pi)) 0.75 (if z.abs ≤ 2 then 1 else 0.28)

/-- 画素の絵 `g` の、画素座標 `(x, y)` での値（双線形補間。外は 0）。 -/
def sample (g : FloatArray) (x y : Float) : Float :=
  let m := (W - 1).toFloat
  if x < 0 || y < 0 || x > m || y > m then 0 else
  let i := min (W - 2) x.floor.toUInt64.toNat
  let j := min (W - 2) y.floor.toUInt64.toNat
  let a := x - i.toFloat
  let b := y - j.toFloat
  let v := fun i j => g.get! (j * W + i)
  (1 - b) * ((1 - a) * v i j + a * v (i + 1) j) + b * ((1 - a) * v i (j + 1) + a * v (i + 1) (j + 1))

def grid (f : Cx → Float) : FloatArray :=
  let rows := parMap W fun j => Id.run do
    let mut r : FloatArray := .emptyWithCapacity W
    for i in [0:W] do r := r.push (f ⟨linspace (-2) 2 W i, linspace (-2) 2 W j⟩)
    return r
  rows.foldl (fun a r => r.foldl FloatArray.push a) (.emptyWithCapacity (W * W))

def main : IO Unit := do
  let px := fun (t : Float) => (t + 2) / 4 * (W - 1).toFloat
  let c0 : Cx := ⟨-0.122, 0.745⟩
  let mut body := ""
  let mut k := 0
  for n in [1, 2, 3, 5, 12] do
    let p : Panel := { px := 50 + 290 * k.toFloat, py := 45, pw := 250, ph := 250, r := ⟨-2.1, 0.9, -1.5, 1.5⟩, title := s!"場 Z(c)：{n} 回目" }
    body := body ++ p.frame ++ p.image (field n)
    k := k + 1
  let mut g := grid fun z =>
    if z.abs ≤ 2 then
      let q := (z.arg / pi * 6).floor + (z.abs * 4).floor
      0.45 + 0.55 * (q - 2 * (q / 2).floor)
    else 0
  k := 0
  for n in [0:13] do
    if [0, 1, 2, 4, 12].contains n then
      let p : Panel := { px := 50 + 290 * k.toFloat, py := 360, pw := 250, ph := 250, r := ⟨-2, 2, -2, 2⟩, title := "絵 g(z)：" ++ if n == 0 then "最初の円板" else s!"{n} 回写した後" }
      let cur := g
      let d := 4 / (S - 1).toFloat
      body := body ++ p.frame ++ p.image (render S S fun i j =>
        cmap magma (sample cur (px (i.toFloat * d - 2)) (px (j.toFloat * d - 2))))
      k := k + 1
    let cur := g
    g := grid fun z => let w := z * z + c0; sample cur (px w.re) (px w.im)
  saveSvg "plane_map.svg" 1490 645 body
