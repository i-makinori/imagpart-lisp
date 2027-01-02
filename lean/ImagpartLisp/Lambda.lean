import ImagpartLisp.Theorems.Poly
/-!
# λ項（ド・ブラウン指数）を多項式として計算する

  変数 n : (n+1) z      適用 f g : 1 + z f(z^2) + z^2 g(z^2)      抽象 λ.b : 2 + z b(z^2)

`h(0)` が 0, 1, 2 のどれかで、変数・適用・抽象を見分ける。
計算は多項式のまま行う。停止することは、`car` / `cdr` で項が必ず減ることから従う。
-/
set_option linter.unusedVariables false
namespace ImagpartLisp.Lam
open Poly (car cdr coeff node)

def var (n : Nat) : Poly := [(1, (n : Int) + 1)]
def app (f g : Poly) : Poly := node 1 f g
def lam (b : Poly) : Poly := node 2 b []

def tag (h : Poly) : Int := coeff h 0
/-- 変数の番号。 -/
def idx (h : Poly) : Nat := (coeff h 1 - 1).toNat

theorem car_lt {h : Poly} (ht : tag h ≠ 0) : (car h).length < h.length :=
  Poly.length_car_lt ht
theorem cdr_lt {h : Poly} (ht : tag h ≠ 0) : (cdr h).length < h.length :=
  Poly.length_cdr_lt ht

/-- 番号 `c` 以上の変数を `d` だけずらす。 -/
def shift (h : Poly) (d : Nat) (c : Nat := 0) : Poly :=
  if h0 : tag h = 0 then (if idx h ≥ c then var (idx h + d) else h)
  else if tag h = 1 then app (shift (car h) d c) (shift (cdr h) d c)
  else lam (shift (car h) d (c + 1))
termination_by h.length
decreasing_by all_goals first | exact car_lt h0 | exact cdr_lt h0

/-- 変数 `j` を `s` に置き換え、外側の番号を1つ詰める。 -/
def subst (h s : Poly) (j : Nat := 0) : Poly :=
  if h0 : tag h = 0 then
    if idx h = j then shift s j else if idx h > j then var (idx h - 1) else h
  else if tag h = 1 then app (subst (car h) s j) (subst (cdr h) s j)
  else lam (subst (car h) s (j + 1))
termination_by h.length
decreasing_by all_goals first | exact car_lt h0 | exact cdr_lt h0

/-- 最左最外の1ステップ。正規形なら `h` 自身。 -/
def beta (h : Poly) : Poly :=
  if h0 : tag h = 0 then h
  else if tag h = 2 then lam (beta (car h))
  else if tag (car h) = 2 then subst (car (car h)) (cdr h)
  else
    let f := beta (car h)
    if f ≠ car h then app f (cdr h) else app (car h) (beta (cdr h))
termination_by h.length
decreasing_by all_goals first | exact car_lt h0 | exact cdr_lt h0

def apps (f : Poly) (xs : List Poly) : Poly := xs.foldl app f

partial def «show» (h : Poly) : String :=
  if tag h == 0 then toString (idx h)
  else if tag h == 1 then s!"({«show» (car h)} {«show» (cdr h)})"
  else "λ" ++ «show» (car h)

/-- `h` から始めて `n` 歩の軌道（長さ `n+1`）。 -/
def orbit (h : Poly) (n : Nat) : Array Poly := Id.run do
  let mut o := #[h]
  let mut x := h
  for _ in [0:n] do
    x := beta x
    o := o.push x
  return o

def two : Poly := lam (lam (app (var 1) (app (var 1) (var 0))))
def four : Poly := lam (lam (app (var 1) (app (var 1) (app (var 1) (app (var 1) (var 0))))))
def plus : Poly := lam (lam (lam (lam (apps (var 3) [var 1, apps (var 2) [var 1, var 0]]))))
def half : Poly := lam (app (var 1) (app (var 0) (var 0)))
def Y : Poly := lam (app half half)
def w2 : Poly := lam (app (var 0) (var 0))
def M3 : Poly := lam (lam (apps (var 0) [var 1, var 0]))

end ImagpartLisp.Lam
