import ImagpartLisp
import ImagpartLisp.Theorems.Tree
/-!
S式を正則函数として表し、零点と値の射影を描く。出力: lisp_fractal.svg
  nil = 0,  cons(f,g)(z) = 1 + z*( f(z^2) + z*g(z^2) )

アトムが nil だけなら、係数は 0 か 1。深さ5以下なら次数は 30 以下なので、
S式1つを 31 ビットの整数で表せる（k 番目のビットが z^k の係数）。
-/
open ImagpartLisp

/-- ビット e を 2e に移す。 -/
def spread (f : UInt64) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for e in [0:16] do
    if (f >>> e.toUInt64) &&& 1 == 1 then r := r ||| ((1 : UInt64) <<< (2 * e).toUInt64)
  return r

/-- 深さ `d` 以下の全S式。 -/
def allTrees : Nat → Array UInt64
  | 0 => #[0]
  | d + 1 => Id.run do
    let c := allTrees d
    let s := c.map spread
    let mut out : Array UInt64 := Array.mkEmpty (c.size * c.size + 1)
    out := out.push 0
    for f in s do
      for g in s do
        out := out.push ((1 : UInt64) ||| (f <<< 1) ||| (g <<< 2))
    return out

/-- 番号 k の場所の親：道の最後の1歩を外した場所の番号。 -/
def parent (k : Nat) : Nat := exponent (path k).dropLast

def coeffs (m : UInt64) : FloatArray := Id.run do
  let mut a := .emptyWithCapacity 32
  for k in [0:31] do a := a.push (if (m >>> k.toUInt64) &&& 1 == 1 then 1 else 0)
  return a

structure Tally where
  hist : Hist
  count : Nat
  most : Float

/-- 埋め込み E を `k` 回掛けたS式の、点 z での値。E(nil)=nil, E(x . y)=(E(x) E(y))。
深さ `d` 以下の全S式について並べる。 -/
def values (k : Nat) : Nat → Cx → Array Cx
  | 0, _ => #[0]
  | d + 1, z => Id.run do
    let z2 := z * z
    let w := z2 * z2
    let (s, a, b) := match k with
      | 0 => ((1 : Cx), (values 0 d z2).map (· * z), (values 0 d z2).map (· * z2))
      | 1 => (1 + z2, (values 1 d z2).map (· * z), (values 1 d w).map (· * w))
      | _ => (1 + z2, (values 2 d z2).map (· * z), (values 2 d (w * w)).map fun v => (1 + w * w + w * v) * w)
    let mut out := Array.mkEmpty (a.size * b.size + 1)
    out := out.push 0
    for x in a do
      let x := s + x
      for y in b do out := out.push (x + y)
    return out

/-- 小数点以下 10 桁に丸めたときの、異なる値の数。 -/
def distinct (v : Array Cx) : Nat :=
  let key := fun (z : Cx) => ((z.re * 1e10).round.toInt64, (z.im * 1e10).round.toInt64)
  (v.foldl (fun (s : Std.HashSet (Int64 × Int64)) z => s.insert (key z)) (.emptyWithCapacity v.size)).size

def main : IO Unit := do
  for d in [1:6] do
    let c := allTrees d
    IO.println s!"{d} ({c.size}, {2 ^ d - 1}) distinct {(Std.HashSet.ofArray c).size}"
  let C := allTrees 5
  -- 確認: 番号 k のノードが cons なら、その親も cons である
  for k in [1:31] do
    let p := (parent k).toUInt64
    unless C.all fun m => (m >>> k.toUInt64) &&& 1 ≤ (m >>> p) &&& 1 do
      throw <| IO.userError s!"番号 {k} の親が対ではありません"
  -- 零点の2次元ヒストグラム
  let t ← IO.monoMsNow
  let R := 1.7
  let size := 560
  let parts := 16
  let accs := parMap parts fun p => Id.run do
    let mut acc : Tally := ⟨.empty size ⟨-R, R, -R, R⟩, 0, 0⟩
    for i in [p * C.size / parts : (p + 1) * C.size / parts] do
      let m := C[i]!
      if m > 1 then
        acc := Roots.fold (coeffs m) m.toNat.log2
          (fun (⟨h, n, x⟩ : Tally) z => ⟨h.add z.re z.im, n + 1, max x z.abs⟩) acc
    return acc
  let acc := accs.foldl (fun a b => Tally.mk (a.hist.merge b.hist) (a.count + b.count) (max a.most b.most))
    (⟨.empty size ⟨-R, R, -R, R⟩, 0, 0⟩ : Tally)
  IO.println s!"roots {acc.count} max|root| {acc.most} {fmt (((← IO.monoMsNow) - t).toFloat / 1000)}s"
  let a : Panel := { px := 50, py := 50, pw := 560, ph := 560, r := ⟨-R, R, -R, R⟩, title := "全S式（深さ5以下）の多項式の零点" }
  let mut body := a.frame ++ a.image acc.hist.image
  let z := Cx.polar 0.93 1.9
  let titles := #["値の射影：埋め込みなし", "値の射影：埋め込み E を1回", "値の射影：埋め込み E を2回"]
  for k in [0:3] do
    let v := (values k 5 z).extract 1 (C.size)
    IO.println s!"{k} {v.size} {distinct v}"
    let r := (fit v 0).square
    let (cx, cy, s) := ((r.x₀ + r.x₁) / 2, (r.y₀ + r.y₁) / 2, (r.x₁ - r.x₀) / 2 * 1.05)
    let r : Range := ⟨cx - s, cx + s, cy - s, cy + s⟩
    let h := v.foldl (fun (h : Hist) z => h.add z.re z.im) (.empty size r)
    let p : Panel := { a with px := 50 + 620 * ((k + 1) % 2).toFloat, py := 50 + 630 * ((k + 1) / 2).toFloat, r, title := titles[k]! }
    body := body ++ p.frame ++ p.image h.image
  saveSvg "lisp_fractal.svg" 1260 1270 body
