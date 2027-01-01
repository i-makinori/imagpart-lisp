import ImagpartLisp
/-!
計算を、正則函数の空間の力学系として見る。出力: lisp_dynamics.svg
差分系: h(t+dt) = Phi(h(t))           Phi は1ステップの計算
微分系: u' = 2k a(t)(Phi([w]) - u),  w' = 2k (1-a(t))([u] - w)    [.] は係数を最も近い整数に丸める
-/
open ImagpartLisp

def orFail {α : Type} (m : String) : Option α → IO α
  | some a => return a
  | none => throw <| IO.userError m

/-- 停止した状態 `(V v . k)` の `v`。 -/
def answer (ns : Names) (h : Poly) : String := h.cdr.car.show ns

def terms : List (String × String × Poly) := [
  ("2 + 2（停止する）", "#ff9f43", Lam.apps Lam.plus [Lam.two, Lam.two]),
  ("Y f（止まらないが収束）", "#4db8ff", Lam.app Lam.Y (Lam.var 0)),
  ("Ω（止まらず動かない）", "#c9c9c9", Lam.app Lam.w2 Lam.w2),
  ("M a M（振動する）", "#ff5a8a", Lam.apps Lam.M3 [Lam.var 0, Lam.M3])]

/-- L(z) = 1 + z³ + z² L(z²)：Y f の極限。 -/
partial def limitY (z : Cx) : Cx :=
  if z.abs < 1e-18 then 1 else 1 + z.pow 3 + z * z * limitY (z * z)

def main : IO Unit := do
  let (e0, ns) := (build (V := Poly) PROG).run Names.machine
  let (q0, ns) := (build (V := Tree) (onLisp PROG)).run ns
  let (e1, ns) := (build (V := Poly) (onLisp PROG)).run ns
  let o0 ← orFail "Lisp の機械が、正しくない状態に入りました" (Machine.orbit e0)
  IO.println s!"Lisp: steps {o0.size - 1} {answer ns o0.back!}"
  let oT ← orFail "Lisp on Lisp の機械が、正しくない状態に入りました" (Machine.orbit q0)
  let tr := oT.map (·.at z0)
  IO.println s!"Lisp on Lisp（普通の対）: steps {oT.size - 1} {answer ns oT.back!.toPoly}"
  let t ← IO.monoMsNow
  let oP ← orFail "多項式の機械が、正しくない状態に入りました" (Machine.orbit e1)
  let most := oP.foldl (fun m h => max m h.length) 0
  let gap := (oP.zip tr).foldl (fun m (h, z) => max m (Poly.at h z0 - z).abs) (0 : Float)
  IO.println s!"多項式だけで実行: steps {oP.size - 1} {answer ns oP.back!}  terms max {most}  {fmt (((← IO.monoMsNow) - t).toFloat / 1000)}s  軌道の差 {sci gap}"
  let mut curves : Array (String × String × Array Cx) := #[]
  let mut stop := 0
  for (name, color, h) in terms do
    let o := Lam.orbit h 41
    let at? := (List.range 40).find? fun i => o[i + 1]! == o[i]!
    IO.println s!"{name} {Lam.show h} | 不動点に入る時刻 {(at?.map toString).getD "なし"} | {(Lam.show o[4]!).take 70}"
    curves := curves.push (name, color, (o.take 41).map (·.at z0))
    if name.startsWith "2" then
      stop := at?.getD 0
      unless o[40]! == Lam.four do throw <| IO.userError "2 + 2 が 4 になりません"
    if name.startsWith "Y" then
      IO.println s!"   t→∞ の極限 L(z)=1+z^3+z^2 L(z^2) との差: {[4, 6, 8, 10, 40].map fun i => sci (o[i]!.at z0 - limitY z0).abs}"
    if name.startsWith "M" then
      unless o[0]! == o[2]! && o[1]! != o[2]! do throw <| IO.userError "M a M が振動しません"
  let start := Lam.apps Lam.plus [Lam.two, Lam.two]
  let (path, states) := Ode.solve Lam.beta start (stop + 2)
  let ref := Lam.orbit start (stop + 2)
  IO.println s!"微分方程式と差分方程式の一致: {states == ref} （{ref.size} 時点）"
  -- 図
  let a : Panel := { px := 60, py := 50, pw := 520, ph := 520, r := (fit tr).square, title := s!"Lisp on Lisp の状態の軌道（{tr.size - 1} ステップ）" }
  let b : Panel := { a with px := 760, r := fit (curves.foldl (fun s c => s ++ c.2.2) #[]), title := "λ項の軌道（1点 z0 での値）" }
  let c : Panel := { a with px := 1350, r := ⟨-0.5, 15.5, 0.2, 2.9⟩, title := "時間変化 |h(z0)|" }
  let n := tr.size
  let mut s := a.frame ++ a.line tr "#6f86a8" 0.3 "stroke-opacity='.6'"
  for i in [0:n] do
    s := s ++ a.dot tr[i]! 1.6 (cmap viridis (i.toFloat / n.toFloat)).css
  s := s ++ a.dot tr[0]! 6 "#4db8ff" "stroke='#fff'" ++ a.label tr[0]! 10 18 "開始"
    ++ a.star tr[n - 1]! 11 "#ff5a4d" ++ a.label tr[n - 1]! (-12) 24 "停止：(a b c d)" "end"
    ++ a.colorbar viridis n "時刻 t / δt" ++ b.frame ++ c.frame
  for (_, color, o) in curves do
    s := s ++ b.line o color 1 ++ String.join (o.toList.map (b.dot · 3 color)) ++ b.star o[o.size - 1]! 9 color
    let m := (o.take 16).mapIdx fun i z => (⟨i.toFloat, z.abs⟩ : Cx)
    if color != "#ff9f43" then s := s ++ c.line m color 0.8 "stroke-dasharray='4 3'"
    s := s ++ String.join (m.toList.map (c.dot · 3.5 color))
  s := s ++ c.line (path.mapIdx fun i z => ⟨(i + 1).toFloat / 64, z.abs⟩) "#ff9f43" 1.8
  let items := curves.toList.map fun (n, c, _) => (c, n)
  s := s ++ b.legend 290 10 220 items ++ c.legend 270 190 240 (items ++ [("#ff9f43", "実線：2 + 2 の微分方程式の解")])
    ++ Panel.text (c.px + c.pw / 2) (c.py + c.ph + 34) "時刻 t / δt" 12 "#ccc" "middle"
  saveSvg "lisp_dynamics.svg" 1900 610 s
