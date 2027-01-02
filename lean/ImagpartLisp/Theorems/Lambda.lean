import ImagpartLisp.Lambda
/-!
# λ項の計算は、多項式の上でも同じ（証明）

普通のデータ構造で書いたλ項 `Term` の β 簡約と、多項式の上の `Lam.beta` が一致する。
-/
namespace ImagpartLisp.Lam
open Poly

inductive Term where
  | var (n : Nat)
  | app (f g : Term)
  | lam (b : Term)
  deriving DecidableEq

namespace Term

def toPoly : Term → Poly
  | .var n => Lam.var n
  | .app f g => Lam.app f.toPoly g.toPoly
  | .lam b => Lam.lam b.toPoly

def shift : Term → Nat → Nat → Term
  | .var n, d, c => if n ≥ c then .var (n + d) else .var n
  | .app f g, d, c => .app (f.shift d c) (g.shift d c)
  | .lam b, d, c => .lam (b.shift d (c + 1))

def subst : Term → Term → Nat → Term
  | .var n, s, j => if n = j then s.shift j 0 else if n > j then .var (n - 1) else .var n
  | .app f g, s, j => .app (f.subst s j) (g.subst s j)
  | .lam b, s, j => .lam (b.subst s (j + 1))

def beta : Term → Term
  | .var n => .var n
  | .lam b => .lam b.beta
  | .app (.lam b) g => b.subst g 0
  | .app f g => if f.beta ≠ f then .app f.beta g else .app f g.beta

end Term

@[simp] theorem tag_var (n : Nat) : tag (var n) = 0 := by simp [tag, var, coeff]
@[simp] theorem idx_var (n : Nat) : idx (var n) = n := by simp [idx, var, coeff]
@[simp] theorem tag_app (f g : Poly) : tag (app f g) = 1 := coeff_node_zero 1 f g
@[simp] theorem tag_lam (b : Poly) : tag (lam b) = 2 := coeff_node_zero 2 b []
@[simp] theorem car_app (f g : Poly) : car (app f g) = f := car_node 1 f g
@[simp] theorem cdr_app (f g : Poly) : cdr (app f g) = g := cdr_node 1 f g
@[simp] theorem car_lam (b : Poly) : car (lam b) = b := car_node 2 b []

/-- 異なるλ項は、異なる多項式になる。 -/
theorem toPoly_inj : ∀ {s t : Term}, s.toPoly = t.toPoly → s = t
  | .var m, .var n, h => by have := congrArg idx h; simp [Term.toPoly] at this; rw [this]
  | .app a b, .app c d, h => by
    have h₁ := congrArg car h; have h₂ := congrArg cdr h
    simp only [Term.toPoly, car_app, cdr_app] at h₁ h₂
    rw [toPoly_inj h₁, toPoly_inj h₂]
  | .lam a, .lam b, h => by
    have h₁ := congrArg car h
    simp only [Term.toPoly, car_lam] at h₁
    rw [toPoly_inj h₁]
  | .var _, .app _ _, h | .var _, .lam _, h | .app _ _, .var _, h | .app _ _, .lam _, h
  | .lam _, .var _, h | .lam _, .app _ _, h => by
    have := congrArg tag h; simp [Term.toPoly] at this

theorem shift_toPoly (t : Term) : ∀ d c, shift t.toPoly d c = (t.shift d c).toPoly := by
  induction t with
  | var n => intro d c; rw [Term.toPoly, shift]; simp only [tag_var, idx_var, Term.shift, dite_true]; split <;> rfl
  | app f g ihf ihg => intro d c; rw [Term.toPoly, shift]; simp [ihf, ihg, Term.shift, Term.toPoly]
  | lam b ih => intro d c; rw [Term.toPoly, shift]; simp [ih, Term.shift, Term.toPoly]

theorem subst_toPoly (t s : Term) : ∀ j, subst t.toPoly s.toPoly j = (t.subst s j).toPoly := by
  induction t with
  | var n =>
    intro j; rw [Term.toPoly, subst]; simp only [tag_var, idx_var, Term.subst, shift_toPoly]
    simp only [dite_true]
    split
    · rfl
    · split <;> simp [Term.toPoly]
  | app f g ihf ihg => intro j; rw [Term.toPoly, subst]; simp [ihf, ihg, Term.subst, Term.toPoly]
  | lam b ih => intro j; rw [Term.toPoly, subst]; simp [ih, Term.subst, Term.toPoly]

/-- **多項式の上の β 簡約は、λ項の β 簡約と一致する。** -/
theorem beta_toPoly (t : Term) : beta t.toPoly = t.beta.toPoly := by
  induction t with
  | var n => rw [Term.toPoly, beta]; simp [Term.beta, Term.toPoly]
  | lam b ih => rw [Term.toPoly, beta]; simp [Term.beta, Term.toPoly, ih]
  | app f g ihf ihg =>
    rw [Term.toPoly, beta]
    cases f with
    | lam b => simp [Term.beta, Term.toPoly, subst_toPoly]
    | var n => simp [Term.toPoly] at ihf ⊢; simp [ihf, ihg, Term.beta, Term.toPoly]
    | app a b =>
      have hne : tag (Term.app a b).toPoly ≠ 2 := by simp [Term.toPoly]
      simp only [tag_app, car_app, cdr_app, ite_eq_right hne, ihf, ihg, Term.beta]
      by_cases h : (Term.app a b).beta = Term.app a b
      · simp [h, Term.toPoly]
      · have h' : (Term.app a b).beta.toPoly ≠ (Term.app a b).toPoly := fun e => h (toPoly_inj e)
        rw [ite_eq_left h, ite_eq_left h']; rfl

end ImagpartLisp.Lam
