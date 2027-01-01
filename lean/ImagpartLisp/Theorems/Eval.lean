import ImagpartLisp.Eval
import ImagpartLisp.Machine
import ImagpartLisp.Theorems.Tree
/-!
# 普通の Lisp と、多項式の上の Lisp は同じ計算をする（証明）

普通の対の上で式 `e` の評価が値 `v` を返すなら、多項式の上でも、`e` の多項式の評価は
`v` の多項式を返す。歩数も、途中に現れる値の列も対応する。1歩ずつの機械 `Phi` も同じ。
-/
namespace ImagpartLisp

def Log.toPoly (s : Log Tree) : Log Poly :=
  { steps := s.steps, keep := s.keep, trace := s.trace.map Tree.toPoly }

/-- `mT` が成功するなら、`mP` は写した結果で成功する。 -/
def Sim (mT : Run Tree Tree) (mP : Run Poly Poly) : Prop :=
  ∀ s v s', mT s = .ok (v, s') → mP s.toPoly = .ok (v.toPoly, s'.toPoly)

section lemmas

theorem run_bind {V α β : Type} (m : Run V α) (k : α → Run V β) (s : Log V) :
    (m >>= k) s = match m s with
      | .ok (a, s') => k a s'
      | .error e => .error e := by
  show (StateT.bind m k) s = _
  unfold StateT.bind
  show Except.bind (m s) _ = _
  cases m s <;> rfl

theorem Sim.bind {mT : Run Tree Tree} {mP : Run Poly Poly} {kT : Tree → Run Tree Tree}
    {kP : Poly → Run Poly Poly} (hm : Sim mT mP) (hk : ∀ t, Sim (kT t) (kP t.toPoly)) :
    Sim (mT >>= kT) (mP >>= kP) := by
  intro s v s' h
  rw [run_bind] at h
  cases hT : mT s with
  | error e => rw [hT] at h; cases h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hT] at h
    rw [run_bind, hm s a s₁ hT]
    exact hk a s₁ v s' h

theorem Sim.pure (t : Tree) {p : Poly} (h : p = t.toPoly) :
    Sim (Pure.pure t) (Pure.pure p) := by
  intro s v s' e; cases e; subst h; rfl

theorem Sim.ofOpt {o : Option Tree} {p : Option Poly} (h : ∀ t, o = some t → p = some t.toPoly) :
    Sim (ofOpt o) (ofOpt p) := by
  intro s v s' e
  cases o with
  | none => cases e
  | some t => cases e; rw [h _ rfl]; rfl

theorem Sim.fail {e : Err Tree} {m : Run Poly Poly} : Sim (fail e) m := by
  intro s v s' h; cases h

theorem Sim.logged (t : Tree) : Sim (logged t) (logged t.toPoly) := by
  intro s v s' h
  cases h
  cases hk : s.keep <;> simp [ImagpartLisp.logged, Log.toPoly, hk]

theorem Sim.ite {b : Bool} {c : Bool} {mT nT : Run Tree Tree} {mP nP : Run Poly Poly}
    (hbc : c = b) (h₁ : Sim mT mP) (h₂ : Sim nT nP) :
    Sim (if b then mT else nT) (if c then mP else nP) := by
  subst hbc; cases c <;> assumption

theorem Sim.tick {kT : Run Tree Tree} {kP : Run Poly Poly} (h : Sim kT kP) :
    Sim (ImagpartLisp.tick >>= fun _ => kT) (ImagpartLisp.tick >>= fun _ => kP) := by
  intro s v s' e
  rw [run_bind] at e ⊢
  exact h _ v s' e

theorem car_sim (x : Tree) : ∀ t, Kernel.car x = some t → Kernel.car x.toPoly = some t.toPoly := by
  intro t h; cases x with
  | atom n => cases h
  | cons a b => cases h; simp [Kernel.car, Tree.toPoly]

theorem cdr_sim (x : Tree) : ∀ t, Kernel.cdr x = some t → Kernel.cdr x.toPoly = some t.toPoly := by
  intro t h; cases x with
  | atom n => cases h
  | cons a b => cases h; simp [Kernel.cdr, Tree.toPoly]

theorem atom_sim (x : Tree) : Kernel.atom x.toPoly = Kernel.atom x := atom_toPoly x
theorem eq_sim (x y : Tree) : Kernel.eq x.toPoly y.toPoly = Kernel.eq x y := eq_toPoly x y
theorem isSym_sim (x : Tree) (n : Nat) : isSym x.toPoly n = isSym x n := eq_toPoly x (.atom n)
theorem eq_nil_sim (x : Tree) : Kernel.eq x.toPoly nil = Kernel.eq x nil := eq_toPoly x (.atom 0)
theorem ofBool_sim (b : Bool) : (ofBool b : Poly) = (ofBool b : Tree).toPoly := by cases b <;> rfl

end lemmas

/-- `Sim` の目標を、評価器の形にそって分解する。 -/
macro "sim" : tactic => `(tactic| repeat' first
  | exact Sim.fail
  | exact Sim.logged _
  | exact Sim.ofOpt (car_sim _)
  | exact Sim.ofOpt (cdr_sim _)
  | exact Sim.pure _ rfl
  | exact Sim.pure _ (by rw [atom_sim]; exact ofBool_sim _)
  | exact Sim.pure _ (by rw [eq_sim]; exact ofBool_sim _)
  | refine Sim.ite (atom_sim _) ?_ ?_
  | refine Sim.ite (isSym_sim _ _) ?_ ?_
  | refine Sim.ite (eq_nil_sim _) ?_ ?_
  | refine Sim.ite (eq_sim _ _) ?_ ?_
  | refine Sim.tick ?_
  | refine Sim.bind ?_ (fun _ => ?_)
  | assumption)

theorem look_sim : ∀ (n : Nat) (x a : Tree), Sim (look n x a) (look n x.toPoly a.toPoly)
  | 0, _, _ => Sim.fail
  | n + 1, x, a => by
    unfold look
    sim
    exact look_sim n x _

theorem ev_sim_all : ∀ n : Nat,
    (∀ e a : Tree, Sim (ev n e a) (ev n e.toPoly a.toPoly)) ∧
    (∀ r a : Tree, Sim (evcon n r a) (evcon n r.toPoly a.toPoly)) ∧
    (∀ ps r a b : Tree, Sim (bindArgs n ps r a b) (bindArgs n ps.toPoly r.toPoly a.toPoly b.toPoly))
  | 0 => ⟨fun _ _ => Sim.fail, fun _ _ => Sim.fail, fun _ _ _ _ => Sim.fail⟩
  | n + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := ev_sim_all n
    refine ⟨fun e a => ?_, fun r a => ?_, fun ps r a b => ?_⟩
    · unfold ev
      sim
      all_goals first
        | exact look_sim _ _ _
        | exact h₁ _ _
        | exact h₂ _ _
        | exact h₃ _ _ _ _
        | exact h₁ (.cons _ _) _
        | exact h₁ (.cons _ _) (.cons (.cons _ _) _)
    · unfold evcon
      sim
      all_goals first | exact h₁ _ _ | exact h₂ _ _
    · unfold bindArgs
      sim
      all_goals first | exact h₁ _ _ | exact h₃ _ _ _ (.cons (.cons _ _) _)

/-- **多項式の上の評価は、普通の Lisp の評価と一致する。** 歩数と途中の値も一致する。 -/
theorem ev_toPoly {n : Nat} {e a v : Tree} {s s' : Log Tree} (h : ev n e a s = .ok (v, s')) :
    ev n e.toPoly a.toPoly s.toPoly = .ok (v.toPoly, s'.toPoly) :=
  (ev_sim_all n).1 e a s v s' h

/-! ## 1歩ずつの機械 -/
namespace Machine

def OSim (o : Option Tree) (p : Option Poly) : Prop := ∀ t, o = some t → p = some t.toPoly

theorem OSim.bind {o : Option Tree} {p : Option Poly} {k : Tree → Option Tree}
    {l : Poly → Option Poly} (h : OSim o p) (hk : ∀ t, OSim (k t) (l t.toPoly)) :
    OSim (o >>= k) (p >>= l) := by
  intro t e
  cases o with
  | none => cases e
  | some x => rw [h x rfl]; exact hk x t e

theorem OSim.ite {b c : Bool} {o₁ o₂ : Option Tree} {p₁ p₂ : Option Poly} (hbc : c = b)
    (h₁ : OSim o₁ p₁) (h₂ : OSim o₂ p₂) :
    OSim (if b then o₁ else o₂) (if c then p₁ else p₂) := by
  subst hbc; cases c <;> assumption

theorem OSim.some (t : Tree) {p : Poly} (h : p = t.toPoly) : OSim (Option.some t) (Option.some p) := by
  intro u e; cases e; rw [h]

macro "osim" : tactic => `(tactic| repeat' first
  | exact car_sim _
  | exact cdr_sim _
  | exact OSim.some _ rfl
  | exact OSim.some _ (by simp only [atom_sim, eq_sim, ofBool_sim]; rfl)
  | refine OSim.ite (atom_sim _) ?_ ?_
  | refine OSim.ite (isSym_sim _ _) ?_ ?_
  | refine OSim.ite (eq_nil_sim _) ?_ ?_
  | refine OSim.ite (eq_sim _ _) ?_ ?_
  | refine OSim.ite (by simp only [isSym_sim]) ?_ ?_
  | refine OSim.bind ?_ (fun _ => ?_))

theorem look_sim : ∀ (n : Nat) (x a : Tree), OSim (look n x a) (look n x.toPoly a.toPoly)
  | 0, _, _ => by intro t h; cases h
  | n + 1, x, a => by
    unfold look
    osim
    exact look_sim n x _

/-- **機械の1歩 `Phi` は、多項式への写像と交換する。** -/
theorem Phi_toPoly (n : Nat) (h g : Tree) (e : Phi h n = some g) :
    Phi h.toPoly n = some g.toPoly := by
  revert g
  show OSim _ _
  unfold Phi stepE stepV
  osim
  all_goals exact look_sim _ _ _

end Machine
end ImagpartLisp
