import ImagpartLisp
import ImagpartLisp.Theorems
/-!
代数的性質と、Lisp on Lisp の一致を実行して検査する。

Python 版が乱数で確かめていた性質は、`ImagpartLisp/Theorems/` ですべての場合について証明してある。
ここでの実行は、証明した定義とコンパイルされたプログラムが食い違っていないかを見るためのもの。
-/
open ImagpartLisp

def check (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"失敗: {msg}"

partial def randTree (d : Nat) (r : Rng) : Tree × Rng :=
  let (u, r) := r.unit
  if d == 0 || u < 0.25 then
    let (n, r) := r.nat 10
    (.atom n, r)
  else
    let (a, r) := randTree (d - 1) r
    let (b, r) := randTree (d - 1) r
    (.cons a b, r)

def laws (N : Nat) : IO Unit := do
  let mut r : Rng := ⟨0⟩
  let mut seen : Std.HashMap Poly Tree := {}
  for _ in [0:N / 2] do
    let (s, r₁) := randTree 6 r
    let (t, r₂) := randTree 6 r₁
    let (k, r₃) := r₂.nat 19
    r := r₃
    let f := s.toPoly
    let g := t.toPoly
    let h := Poly.cons f g
    let z : Rat := ((k : Rat) - 9) / 10
    check (h.car == f && h.cdr == g && !h.atom) "car / cdr"
    check (h.eval z == 1 + z * (f.eval (z * z) + z * g.eval (z * z))) "定義式"
    if z != 0 then
      let k := fun (w : Rat) => (h.eval w - 1) / w
      check ((k z + k (-z)) / 2 == f.eval (z * z)) "偶部"
      check ((k z - k (-z)) / (2 * z) == g.eval (z * z)) "奇部"
    check (f.deg < h.deg && g.deg < h.deg) "次数"
    for (t, h) in [(s, f), (t, g)] do
      check (h.toTree? == some t) "多項式から木へ戻す"
      check ((byPaths t []).mergeSort (fun a b => a.1 ≤ b.1) == h) "道ごとの和"
      match seen[h]? with
      | some t' => check (t == t') "単射"
      | none => seen := seen.insert h t
  IO.println s!"代数法則: 木 {N} 個、異なる木 {seen.size} 個、反例なし"
  check ((List.range 2047).all fun e => exponent (path e) == e && (path e).length ≤ 10) "道と指数"
  IO.println "道と指数: 指数 0..2046 が長さ10以下の道と1対1"

/-- 名前の表から、証明で使った `SelfEval.Names` を作る。 -/
def selfNames (ns : Names) : Option SelfEval.Names :=
  let f := fun s => (ns.idxOf? s).getD 0
  let l := ["x", "y", "c", "a", "p", "r", "b", "e", "look", "evcon", "bind", "eval"].map f
  match l with
  | [x, y, c, a, p, r, b, e, look, evcon, bind, eval] =>
    if h : [x, y, c, a, p, r, b, e, look, evcon, bind, eval].Nodup ∧
        (8 < look ∧ 8 < evcon ∧ 8 < bind ∧ 8 < eval) then
      some { x, y, c, a, p, r, b, e, look, evcon, bind, eval, nodup := h.1, fresh := h.2 }
    else none
  | _ => none

def get {V α : Type} (sh : V → String) : Except (Err V) α → IO α
  | .ok a => return a
  | .error m => throw <| IO.userError (m.msg sh)

def main : IO Unit := do
  laws 20000
  let mut ns := Names.init
  for (name, p) in tests do
    let t ← IO.monoMsNow
    let (e0, ns₁) := (build (V := Poly) p).run ns
    let (e1, ns₂) := (build (V := Poly) (onLisp p)).run ns₁
    ns := ns₂
    let (v0, m0) ← get (Poly.show ns) (run e0)
    let (v1, m1) ← get (Poly.show ns) (run e1)
    check (v0 == v1) s!"{name}: Lisp on Lisp の答え"
    let (tp, _) := (build (V := Tree) p).run ns
    let (w, m) ← get (Tree.show ns) (run tp)
    check (w.toPoly == v0 && m.steps == m0.steps) s!"{name}: 普通の対との照合"
    -- 証明で扱った式が、文字列から読んだ式と同じものであること
    let some N := selfNames ns | throw <| IO.userError "名前が重なっています"
    check ((N.onLisp tp).toPoly == e1) s!"{name}: 証明で扱った式との照合"
    IO.println s!"{name}  答え {(v0.show ns).take 60}  歩数 {m0.steps} -> {m1.steps}  項数 {e0.length} -> {e1.length}  次数 {e0.deg} -> {e1.deg}  {fmt (((← IO.monoMsNow) - t).toFloat / 1000) 2}s"
    if name == "quine" then
      check (v0 == e0) "quine"
      IO.println "  quine の値は、その式自身と同じ多項式"
  let (ex, _) := (build (V := Poly) (parse! "(a (b c))")).run ns
  IO.println s!"例 (a (b c)) = {ex}"
  IO.println s!"名前の番号（11 から） {(ns.toList.drop 11)}"
