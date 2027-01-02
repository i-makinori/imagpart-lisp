import ImagpartLisp
/-! 複素函数の上の Pure Lisp と、その上の Pure Lisp（Lisp on Lisp）。出力: complex_lisp.svg -/
open ImagpartLisp

def runLevel (name : String) (V : Type) [Kernel V] [Inhabited V] (sh : Names → V → String)
    (level : Nat) (src : SExp) (keep : Bool) (ns : Names) : IO (V × V × List V × Names) := do
  let t ← IO.monoMsNow
  let (e, ns) := (build (V := V) src).run ns
  match run e keep with
  | .error m => throw <| IO.userError (m.msg (sh ns))
  | .ok (v, log) =>
    IO.println s!"{name} level {level} -> {sh ns v} | eval steps {log.steps} | {fmt (((← IO.monoMsNow) - t).toFloat / 1000) 2}s"
    return (e, v, log.trace.reverse, ns)

/-- 単位円板の上で、値の偏角を色相、絶対値を濃淡で描く。 -/
def phase (h : Poly) (n : Nat) : Image :=
  let h : Poly := h.takeWhile (·.1 < 3000)
  render n n fun i j =>
    let z : Cx := ⟨linspace (-1) 1 n i, linspace (-1) 1 n j⟩
    if z.abs < 0.995 then
      let w := h.at z
      let l := (w.abs + 1e-12).log2
      hsv (w.arg / (2 * pi)) 0.75 (0.55 + 0.45 * (l - l.floor))
    else (11, 13, 18)

def main : IO Unit := do
  let l1 := onLisp PROG
  let l2 := onLisp l1
  let (p0, v0, _, ns) ← runLevel "Poly" Poly Poly.show 0 PROG true Names.init
  IO.println s!"   項数 {p0.length}  次数 {p0.deg}"
  let (e1, v1, tr, ns) ← runLevel "Poly" Poly Poly.show 1 l1 true ns
  IO.println s!"   項数 {e1.length}  次数 {e1.deg}"
  let (_, _, _, ns) ← runLevel "Tree" Tree Tree.show 0 PROG false ns
  let (_, _, _, ns) ← runLevel "Tree" Tree Tree.show 1 l1 false ns
  let _ ← runLevel "Tree" Tree Tree.show 2 l2 false ns
  unless v0 == v1 do throw <| IO.userError "level 0 と 1 の答えが違います"
  IO.println s!"level 0 と 1 の答えは多項式として一致: {v1}"
  -- car / cdr が本当に函数の偶部・奇部であることの数値確認
  let z : Cx := ⟨0.5, 0.4⟩
  let k := fun (w : Cx) => (e1.at w - 1) / w
  IO.println s!"car err {sci ((k z + k (-z)).scale 0.5 - e1.car.at (z * z)).abs}  cdr err {sci ((k z - k (-z)) / z.scale 2 - e1.cdr.at (z * z)).abs}"
  -- 実行中に現れた値を、現れた順に1度ずつ
  let mut seen : Std.HashSet Poly := {}
  let mut pts : Array (Nat × Cx) := #[]
  let mut i := 0
  for h in tr do
    unless seen.contains h do
      seen := seen.insert h
      pts := pts.push (i, h.at z0)
    i := i + 1
  IO.println s!"returned values {i}  distinct {pts.size}  answer at z0 = {(v1.at z0).show}  program at z0 = {(e1.at z0).show}"
  let disk : Range := ⟨-1, 1, -1, 1⟩
  let a : Panel := { px := 60, py := 50, pw := 520, ph := 520, r := disk, title := "Lisp で書いた Lisp（と入力）という1つの函数" }
  let b : Panel := { a with px := 650, title := "答え (a b c d) という函数" }
  let c : Panel := { a with px := 1240, r := (fit (pts.map (·.2))).square, title := "Lisp on Lisp の実行中に現れた値を1点 z0 で射影" }
  let mut s := a.frame ++ a.image (phase e1 520) ++ b.frame ++ b.image (phase v1 520) ++ c.frame
  for (t, w) in pts do
    s := s ++ c.dot w 4 (cmap viridis (t.toFloat / i.toFloat)).css "fill-opacity='.85'"
  s := s ++ c.star (v1.at z0) 11 "#ff5a4d" ++ c.label (v1.at z0) 12 (-12) "答え (a b c d)"
    ++ c.colorbar viridis i "初めて現れた順（eval が返した順番）"
  saveSvg "complex_lisp.svg" 1860 610 s
