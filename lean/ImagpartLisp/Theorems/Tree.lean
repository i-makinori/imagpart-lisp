import ImagpartLisp.Theorems.Poly
/-!
# S式と多項式の対応（証明）

* 読み方は一通り：異なる木は、異なる多項式になる（`coeff_toPoly_inj`）
* 道と指数の1対1対応（`exponent_path`, `path_exponent`）
* 道ごとの和（`byPaths_perm`）
-/
namespace ImagpartLisp
open Poly

/-- アトムか対かのどちらか一方だけである。 -/
theorem atom_toPoly (t : Tree) : Poly.atom t.toPoly = t.isAtom := by
  cases t <;> simp [Tree.toPoly, Tree.isAtom]

theorem coeff_zero_toPoly (t : Tree) : coeff t.toPoly 0 = if t.isAtom then 0 else 1 := by
  cases t with
  | atom n => by_cases h : n = 0 <;> simp [Tree.toPoly, Tree.isAtom, atomN, h, coeff]
  | cons a b => simp [Tree.toPoly, Tree.isAtom, Poly.cons]

theorem coeff_one_atomN (n : Nat) : coeff (atomN n) 1 = n := by
  unfold atomN; split <;> simp_all [coeff]

/-- **読み方は一通り。** すべての係数が等しい、つまり多項式として等しいなら、元の木も等しい。 -/
theorem coeff_toPoly_inj : ∀ (s t : Tree), (∀ n, coeff s.toPoly n = coeff t.toPoly n) → s = t
  | .atom m, .atom n, h => by
    have := h 1
    simp only [Tree.toPoly, coeff_one_atomN] at this
    rw [Int.ofNat_inj.mp this]
  | .atom _, .cons _ _, h => by
    have := h 0; simp [coeff_zero_toPoly, Tree.isAtom] at this
  | .cons _ _, .atom _, h => by
    have := h 0; simp [coeff_zero_toPoly, Tree.isAtom] at this
  | .cons a b, .cons c d, h => by
    have h₁ : a = c := coeff_toPoly_inj a c fun n => by
      have := h (2 * n + 1)
      simpa only [Tree.toPoly, Poly.cons, coeff_node_odd] using this
    have h₂ : b = d := coeff_toPoly_inj b d fun n => by
      have := h (2 * n + 2)
      simpa only [Tree.toPoly, Poly.cons, coeff_node_even] using this
    rw [h₁, h₂]

/-- プログラム中の表現（項の並び）についても単射。 -/
theorem toPoly_inj {s t : Tree} : s.toPoly = t.toPoly ↔ s = t :=
  ⟨fun h => coeff_toPoly_inj s t fun n => by rw [h], fun h => by rw [h]⟩

theorem eq_toPoly (s t : Tree) : Poly.eq s.toPoly t.toPoly = Tree.eq s t := by
  have h : (s.toPoly == t.toPoly) = decide (s = t) := by
    rw [Bool.eq_iff_iff]; simp [toPoly_inj]
  rw [Poly.eq, atom_toPoly, atom_toPoly, h]
  cases s <;> cases t <;> simp [Tree.isAtom, Tree.eq]
  rw [Bool.eq_iff_iff]; simp

/-! ## 道と指数 -/

/-- 木の中で進む向き。`a` が car、`d` が cdr。 -/
inductive Dir where
  | a | d
  deriving DecidableEq, Repr

/-- 1歩ぶんの規則：S₁ は e を 2e+1 に、S₂ は e を 2e+2 に送る。 -/
def Dir.lift : Dir → Nat → Nat
  | .a, e => 2 * e + 1
  | .d, e => 2 * e + 2

/-- 道（根に近い方が先）の指数。 -/
def exponent : List Dir → Nat
  | [] => 0
  | x :: w => x.lift (exponent w)

/-- 指数から道を復元する（全単射2進法）。 -/
def path (e : Nat) : List Dir :=
  if h : e = 0 then []
  else if e % 2 = 1 then .a :: path (e / 2)
  else .d :: path (e / 2 - 1)
termination_by e

theorem exponent_path (e : Nat) : exponent (path e) = e := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    rw [path]
    split
    · simp [exponent, *]
    · split
      · rw [exponent, ih (e / 2) (by omega), Dir.lift]; omega
      · rw [exponent, ih (e / 2 - 1) (by omega), Dir.lift]; omega

theorem path_exponent : ∀ w : List Dir, path (exponent w) = w
  | [] => by rw [exponent, path]; simp
  | .a :: w => by
    have h1 : (2 * exponent w + 1) % 2 = 1 := by omega
    have h2 : (2 * exponent w + 1) / 2 = exponent w := by omega
    rw [exponent, Dir.lift, path, dite_eq_right (by omega), ite_eq_left h1, h2, path_exponent w]
  | .d :: w => by
    have h1 : ¬ (2 * exponent w + 2) % 2 = 1 := by omega
    have h2 : (2 * exponent w + 2) / 2 - 1 = exponent w := by omega
    rw [exponent, Dir.lift, path, dite_eq_right (by omega), ite_eq_right h1, h2, path_exponent w]

/-- 道ごとの和。道 w の場所が対なら `z^e(w)`、アトム n なら `n z^e(w1)`。 -/
def byPaths : Tree → List Dir → Poly
  | .atom n, w => if n = 0 then [] else [(exponent (w ++ [.a]), (n : Int))]
  | .cons s t, w => (exponent w, 1) :: (byPaths s (w ++ [.a]) ++ byPaths t (w ++ [.d]))

def liftAll (w : List Dir) (e : Nat) : Nat := w.foldr Dir.lift e

theorem exponent_append (w v : List Dir) : exponent (w ++ v) = liftAll w (exponent v) := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.cons_append, exponent, ih, liftAll, List.foldr_cons]

theorem byPaths_perm_aux (t : Tree) : ∀ w : List Dir,
    (byPaths t w).Perm (t.toPoly.map fun m => (liftAll w m.1, m.2)) := by
  induction t with
  | atom n =>
    intro w
    by_cases h : n = 0
    · simp [byPaths, Tree.toPoly, atomN, h]
    · simp [byPaths, Tree.toPoly, atomN, h, exponent_append, exponent, Dir.lift]
  | cons s t ihs iht =>
    intro w
    have e0 : exponent w = liftAll w 0 := by
      have := exponent_append w []; simpa [exponent] using this
    have hm : ∀ (d : Nat) (x : Dir) (h : Poly), (∀ e, x.lift e = 2 * e + d) →
        h.map (fun m => (liftAll (w ++ [x]) m.1, m.2))
          = (up d h).map (fun m => (liftAll w m.1, m.2)) := by
      intro d x h hx
      simp [up, liftAll, hx]
    rw [byPaths, Tree.toPoly, Poly.cons, node, List.map_cons, e0]
    refine List.Perm.cons _ ?_
    refine ((ihs _).append (iht _)).trans ?_
    rw [hm 1 .a _ (fun _ => rfl), hm 2 .d _ (fun _ => rfl), ← List.map_append]
    exact ((List.merge_perm_append _).symm).map _

/-- S式の多項式は、道ごとの和に等しい（項の順番だけが違う）。 -/
theorem byPaths_perm (t : Tree) : (byPaths t []).Perm t.toPoly := by
  have := byPaths_perm_aux t []
  simpa [liftAll] using this

/-! ## 作用素の関係式（テープリッツ・クンツ環の関係） -/
namespace Op

/-- 係数の列。無限個あってもよい（形式的べき級数）。 -/
abbrev Seq := Nat → Int

def S₁ (f : Seq) : Seq := fun n => if n % 2 = 1 then f (n / 2) else 0
def S₂ (f : Seq) : Seq := fun n => if n % 2 = 0 ∧ n ≠ 0 then f (n / 2 - 1) else 0
/-- S₁ の随伴 = car -/
def S₁' (h : Seq) : Seq := fun n => h (2 * n + 1)
/-- S₂ の随伴 = cdr -/
def S₂' (h : Seq) : Seq := fun n => h (2 * n + 2)
/-- P₀ h = h(0) -/
def P₀ (h : Seq) : Seq := fun n => if n = 0 then h 0 else 0

theorem S₁'_S₁ (f : Seq) : S₁' (S₁ f) = f := by
  funext n
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [S₁', S₁, h1, h2, ite_true]
theorem S₂'_S₂ (f : Seq) : S₂' (S₂ f) = f := by
  funext n
  have h1 : (2 * n + 2) % 2 = 0 ∧ 2 * n + 2 ≠ 0 := by omega
  have h2 : (2 * n + 2) / 2 - 1 = n := by omega
  simp only [S₂', S₂, ite_eq_left h1, h2]
theorem S₁'_S₂ (f : Seq) : S₁' (S₂ f) = fun _ => 0 := by
  funext n
  have h1 : ¬ ((2 * n + 1) % 2 = 0 ∧ 2 * n + 1 ≠ 0) := by omega
  simp only [S₁', S₂, ite_eq_right h1]
theorem S₂'_S₁ (f : Seq) : S₂' (S₁ f) = fun _ => 0 := by
  funext n
  have h1 : ¬ (2 * n + 2) % 2 = 1 := by omega
  simp only [S₂', S₁, ite_eq_right h1]

/-- S₁S₁* + S₂S₂* = 1 - P₀：分解してから組み立てると、札 h(0) だけが欠ける。 -/
theorem reassemble (h : Seq) : (fun n => S₁ (S₁' h) n + S₂ (S₂' h) n) = fun n => h n - P₀ h n := by
  funext n
  by_cases h0 : n = 0
  · subst h0; simp [S₁, S₂, P₀]
  · by_cases h1 : n % 2 = 1
    · have h2 : ¬ (n % 2 = 0 ∧ n ≠ 0) := by omega
      have h3 : 2 * (n / 2) + 1 = n := by omega
      simp only [S₁, S₂, P₀, S₁', ite_eq_left h1, ite_eq_right h2, ite_eq_right h0, h3]; omega
    · have h2 : n % 2 = 0 ∧ n ≠ 0 := by omega
      have h3 : 2 * (n / 2 - 1) + 2 = n := by omega
      simp only [S₁, S₂, P₀, S₂', ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, h3]; omega

end Op
end ImagpartLisp
