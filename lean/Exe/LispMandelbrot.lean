import ImagpartLisp
/-!
cons の意味を変えて、S式からマンデルブロ集合を得る。出力: lisp_mandelbrot.svg
  nil = 0,  cons(f,g) = f*g + c   よって x -> (x . x) は x -> x^2 + c
-/
open ImagpartLisp

/-- T₀ = nil, T_{n+1} = cons(T_n, T_n) = T_n² + c の値と、c についての微分。 -/
def PT : Nat → Cx → Cx → Cx → Cx × Cx
  | 0, _, p, d => (p, d)
  | n + 1, c, p, d => PT n c (p * p + c) ((p * d).scale 2 + 1)

/-- `Σ_{j ≠ i} 1/(r_i - r_j)` -/
def repel (r : Array Cx) (i : Nat) : Cx := Id.run do
  let z := r[i]!
  let mut s : Cx := 0
  for j in [0:r.size] do
    if j != i then s := s + 1 / (z - r[j]!)
  return s

/-- T_n の全零点（アーベルト法）。 -/
def roots (n : Nat) : Array Cx × Nat × Float := Id.run do
  let N := 2 ^ (n - 1)
  let mut r := (Array.range N).map fun i =>
    (⟨-0.5, 0⟩ : Cx) + Cx.polar 1.9 (2 * pi * (i.toFloat + 0.37) / N.toFloat)
  let mut it := 0
  for k in [0:3000] do
    it := k
    let cur := r
    let st := parMap N fun i =>
      let (p, d) := PT n cur[i]! 0 0
      let w := if p.re == 0 && p.im == 0 then 0 else p / d
      let s := w / (1 - w * repel cur i)
      let a := s.abs
      if a > 0.1 then s.scale (0.1 / a) else s
    r := (r.zip st).map fun (z, s) => z - s
    if st.foldl (fun m s => max m s.abs) (0 : Float) < 1e-12 then break
  let err := r.foldl (fun m z => let (p, d) := PT n z 0 0; max m (p / d).abs) (0 : Float)
  return (r, it, err)

/-- 400 回まで発散しないか。 -/
def bounded (c : Cx) : Bool := Id.run do
  let mut z : Cx := 0
  for _ in [0:400] do
    z := z * z + c
    unless z.abs ≤ 2.0001 do return false
  return true

/-- 新しい cons を、c の整数係数多項式の上で行う：f*g + c。 -/
def consC (f g : Array Int) : Array Int := Id.run do
  let mut v := Array.replicate (max 2 (f.size + g.size - 1)) (0 : Int)
  for i in [0:f.size] do
    for j in [0:g.size] do
      v := v.modify (i + j) (· + f[i]! * g[j]!)
  v := v.modify 1 (· + 1)
  while v.size > 1 && v.back! == 0 do v := v.pop
  return v

/-- 脱出時間。逃げなければ 0。 -/
def escape (c : Cx) : Nat := Id.run do
  let mut z : Cx := 0
  for i in [0:300] do
    z := z * z + c
    if z.abs > 2 then return i + 1
  return 0

def main : IO Unit := do
  let mut full : Array Cx := #[]
  for n in [1:11] do
    let (r, it, e) := roots n
    IO.println s!"{n} {r.size} {it} {sci e}"
    full := full ++ r
  IO.println s!"centres staying bounded {(full.filter bounded).size} {full.size}"
  -- 新しい cons での全S式を列挙（値が同じものは1つにまとめる）
  let zero : Array Int := #[0]
  let mut S : Std.HashSet (Array Int) := Std.HashSet.ofList [zero]
  for d in [1:7] do
    let l := (S.toArray.filter (· != zero))
    S := S.insert #[0, 1]
    for i in [0:l.size] do
      for j in [i:l.size] do
        S := S.insert (consC l[i]! l[j]!)
    IO.println s!"{d} {S.size} {S.fold (fun m p => max m p.size) 0 - 1}"
  let mut all : Array Cx := #[]
  for p in S do
    if p.size > 2 then
      let a : FloatArray := (p.extract 1 p.size).foldl (fun a c => a.push (floatOfInt c)) .empty
      all := Roots.fold a (a.size - 1) (fun (s : Array Cx) z => s.push z) all
  IO.println s!"all-tree roots {all.size}"
  -- 図
  let W := 560
  let E : Range := ⟨-2.1, 0.7, -1.4, 1.4⟩
  let pt := fun (i j : Nat) => (⟨linspace E.x₀ E.x₁ W i, linspace E.y₀ E.y₁ W j⟩ : Cx)
  let esc := parMap (W * W) fun k => escape (pt (k % W) (k / W))
  let top := (esc.foldl max 0 + 1).toFloat.log
  let inside := fun i j => esc[j * W + i]! == 0
  let base := render W W fun i j =>
    if inside i j then (0, 0, 4) else cmap magma ((esc[j * W + i]! + 1).toFloat.log / top)
  -- 点が少ない図では、1点を `k × k` 画素で描く
  let dots := fun (zs : Array Cx) (k : Nat) => Id.run do
    let mut hit := Array.replicate (W * W) false
    for z in zs do
      let x := (z.re - E.x₀) / (E.x₁ - E.x₀) * W.toFloat
      let y := (z.im - E.y₀) / (E.y₁ - E.y₀) * W.toFloat
      if 0 ≤ x && x < W.toFloat && 0 ≤ y && y < W.toFloat then
        for dy in [0:k] do
          for dx in [0:k] do
            let (i, j) := (x.toUInt64.toNat + dx, y.toUInt64.toNat + dy)
            if i < W && j < W then hit := hit.set! (j * W + i) true
    let lit := hit
    return render W W fun i j =>
      if lit[j * W + i]! then (255, 176, 102)
      else if inside i j && (i == 0 || j == 0 || i + 1 == W || j + 1 == W || !inside (i - 1) j ||
          !inside (i + 1) j || !inside i (j - 1) || !inside i (j + 1)) then (70, 97, 129)
      else (0, 0, 0)
  let a : Panel := { px := 50, py := 50, pw := 560, ph := 560, r := E, title := "マンデルブロ集合 M（脱出時間）" }
  let b : Panel := { a with px := 660, title := "x → (x . x) を10回まで重ねた S式の零点" }
  let c : Panel := { a with px := 1270, title := "新しい cons での全 S式（深さ6以下）の零点" }
  saveSvg "lisp_mandelbrot.svg" 1860 650 (a.frame ++ a.image base ++ b.frame ++ b.image (dots full 2)
    ++ c.frame ++ c.image (dots all 1))
