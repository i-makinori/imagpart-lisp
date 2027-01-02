import ImagpartLisp
/-!
1セル = 1ビットの記憶。セル z の入力を、セル z^2+c の出力に配線するだけの回路。掛け算はしない。
出力: wired_julia.svg
-/
open ImagpartLisp

structure Result where
  s : Array Bool
  beats : Nat
  mismatch : Float
  wires : Nat

def simulate (n : Nat) (c : Cx) (steps : Nat := 40) : Result := Id.run do
  let R := Wiring.R
  let src := Wiring.sources n c
  let wires := src.foldl (fun k s => if s.isSome then k + 1 else k) 0
  let mut s := Array.replicate (n * n) true
  let mut beats := 0
  for k in [0:steps] do
    beats := k
    let t := Wiring.step src s
    if t == s then break
    s := t
  -- 本当の充填ジュリア集合（200 回まで発散しない点）と比べる
  let live := parMap (n * n) fun p => Id.run do
    let mut z : Cx := ⟨Wiring.coord n R (p % n), Wiring.coord n R (p / n)⟩
    for _ in [0:200] do
      z := z * z + c
      if z.abs > 2 then return false
    return true
  let bad := (s.zip live).foldl (fun k (a, b) => if a != b then k + 1 else k) 0
  return ⟨s, beats, bad.toFloat / (n * n).toFloat, wires⟩

def main : IO Unit := do
  let mut body := ""
  let mut row := 0
  for (c, name) in [((⟨-1, 0⟩ : Cx), "c = −1"), (⟨-0.122, 0.745⟩, "c = −0.122 + 0.745i")] do
    let mut col := 0
    for n in [16, 32, 64, 256] do
      let r := simulate n c
      let lit := r.s.foldl (fun k b => if b then k + 1 else k) 0
      IO.println s!"{name} {n} 安定まで {r.beats} 拍  点灯 {lit}  配線 {r.wires} 本  真の集合との不一致 {fmt (100 * r.mismatch)}%"
      let p : Panel := { px := 20 + 300 * col.toFloat, py := 45 + 325 * row.toFloat, pw := 280, ph := 280, r := ⟨0, 1, 0, 1⟩, title := s!"{name}　{n}×{n}", ticks := false }
      body := body ++ p.frame ++ p.image (render n n fun x y => if r.s[y * n + x]! then (255, 90, 60) else (22, 10, 10)) true
      col := col + 1
    row := row + 1
  saveSvg "wired_julia.svg" 1220 670 body
  -- 光: 高さ h = Re(z^3)/3 の薄い面を通した光線の向きは grad h。これが conj(z^2) と一致するか
  let h := fun (z : Cx) => (z * z * z).re / 3
  let d := 1e-5
  let mut r : Rng := ⟨1⟩
  let mut worst := 0.0
  for _ in [0:5] do
    let (x, r₁) := r.unit
    let (y, r₂) := r₁.unit
    r := r₂
    let z : Cx := ⟨4 * x - 2, 4 * y - 2⟩
    let gx := (h (z + ⟨d, 0⟩) - h (z - ⟨d, 0⟩)) / (2 * d)
    let gy := (h (z + ⟨0, d⟩) - h (z - ⟨0, d⟩)) / (2 * d)
    let w := z * z
    worst := max worst (Cx.mk (gx - w.re) (gy + w.im)).abs
  IO.println s!"grad h - conj(z^2) の最大 {sci worst}"
