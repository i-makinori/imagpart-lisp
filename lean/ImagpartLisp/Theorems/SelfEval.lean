import ImagpartLisp.Theorems.Eval
/-!
# Lisp on Lisp は、直接の評価と一致する（証明）

主定理は `onLisp_correct`。**どんなプログラム `p` でも**、直接評価して値 `v` が得られるなら、
Lisp で書いた eval に `p` を渡しても同じ `v` が得られる。

証明の道筋：
1. 「式 e は環境 a で値 v になる」という関係 `D` を、場合分けの規則として書く。
2. `ev` が成功することと `D` が同じだと示す（`D.sound`, `D.complete`）。
3. `D` の規則1つ1つについて、Lisp で書いた eval が同じ答えに着くことを示す（`host`）。

成り立つと言っているのは「直接の評価が値を返すとき」だけである。
エラーになる式や止まらない式を、Lisp on Lisp がどう扱うかは述べていない。
-/
set_option linter.unusedSimpArgs false
namespace ImagpartLisp.SelfEval
open Tree (nil)

local notation "⟪" n "⟫" => Tree.atom n
local infixr:67 " ∷ " => Tree.cons

/-- 環境から値を探す規則。 -/
inductive Look : Tree → Tree → Tree → Prop
  | here {k x v r} : Tree.eq k x = true → Look x ((k ∷ v) ∷ r) v
  | there {k x w r v} : Tree.eq k x = false → Look x r v → Look x ((k ∷ w) ∷ r) v

/-- 評価についての3種類の主張。 -/
inductive Judg where
  /-- 環境 `a` で式 `e` の値は `v`。 -/
  | ev (e a v : Tree)
  /-- cond の枝 `r` を試した結果は `v`。 -/
  | con (r a v : Tree)
  /-- 仮引数 `ps` に `r` の値を結び、環境 `b` に足すと `v`。 -/
  | bind (ps r a b v : Tree)

def bool (b : Bool) : Tree := if b then ⟪1⟫ else nil

/-- 評価の規則。 -/
inductive D : Judg → Prop
  | var {n a v} : Look ⟪n⟫ a v → D (.ev ⟪n⟫ a v)
  | quote {x r a} : D (.ev (⟪Sym.quote⟫ ∷ x ∷ r) a x)
  | cond {r a v} : D (.con r a v) → D (.ev (⟪Sym.cond⟫ ∷ r) a v)
  | atom {x r a u v} : D (.ev x a u) → v = bool u.isAtom → D (.ev (⟪Sym.atom⟫ ∷ x ∷ r) a v)
  | car {x r a u w} : D (.ev x a (u ∷ w)) → D (.ev (⟪Sym.car⟫ ∷ x ∷ r) a u)
  | cdr {x r a u w} : D (.ev x a (u ∷ w)) → D (.ev (⟪Sym.cdr⟫ ∷ x ∷ r) a w)
  | cons {x y r a u w} : D (.ev x a u) → D (.ev y a w) →
      D (.ev (⟪Sym.cons⟫ ∷ x ∷ y ∷ r) a (u ∷ w))
  | eq {x y r a u w v} : D (.ev x a u) → D (.ev y a w) → v = bool (Tree.eq u w) →
      D (.ev (⟪Sym.eq⟫ ∷ x ∷ y ∷ r) a v)
  | call {n r a g v} : (n < 2 ∨ 8 < n) → Look ⟪n⟫ a g → D (.ev (g ∷ r) a v) →
      D (.ev (⟪n⟫ ∷ r) a v)
  | label {p body q r a v} :
      D (.ev (body ∷ r) ((p ∷ ⟪Sym.label⟫ ∷ p ∷ body ∷ q) ∷ a) v) →
      D (.ev ((⟪Sym.label⟫ ∷ p ∷ body ∷ q) ∷ r) a v)
  | lambda {ps body q r a b v} : D (.bind ps r a a b) → D (.ev body b v) →
      D (.ev ((⟪Sym.lambda⟫ ∷ ps ∷ body ∷ q) ∷ r) a v)
  | conT {p x q r a u v} : D (.ev p a u) → Tree.eq u nil = false → D (.ev x a v) →
      D (.con ((p ∷ x ∷ q) ∷ r) a v)
  | conF {p q r a u v} : D (.ev p a u) → Tree.eq u nil = true → D (.con r a v) →
      D (.con ((p ∷ q) ∷ r) a v)
  | bindNil {n r a b} : D (.bind ⟪n⟫ r a b b)
  | bindCons {k ps x r a b u v} : D (.ev x a u) → D (.bind ps r a ((k ∷ u) ∷ b) v) →
      D (.bind (k ∷ ps) (x ∷ r) a b v)

/-! ## `ev` が成功することと `D` の一致 -/
section sound
variable {α : Type}

theorem bind_ok {m : Run Tree Tree} {k : Tree → Run Tree α} {s s' v}
    (h : (m >>= k) s = .ok (v, s')) : ∃ x s₁, m s = .ok (x, s₁) ∧ k x s₁ = .ok (v, s') := by
  rw [run_bind] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- `h : (m >>= k) s = ok _` から、`m` の結果 `x` を取り出し、`h` を残りの計算に置き換える。 -/
local macro "peel" h:ident " with " x:ident hx:ident : tactic =>
  `(tactic| (obtain ⟨$x:ident, _, $hx:ident, h'⟩ := bind_ok $h; clear $h; have $h := h'; clear h'))

theorem tick_ok {k : Unit → Run Tree α} {s s' v}
    (h : (tick >>= k) s = .ok (v, s')) : ∃ s₁, k () s₁ = .ok (v, s') := by
  rw [run_bind] at h; exact ⟨_, h⟩

theorem car_ok {t x : Tree} {s s'} (h : ofOpt (Kernel.car t) s = .ok (x, s')) :
    ∃ w, t = x ∷ w := by
  cases t with
  | atom n => cases h
  | cons a b => cases h; exact ⟨b, rfl⟩

theorem cdr_ok {t x : Tree} {s s'} (h : ofOpt (Kernel.cdr t) s = .ok (x, s')) :
    ∃ w, t = w ∷ x := by
  cases t with
  | atom n => cases h
  | cons a b => cases h; exact ⟨a, rfl⟩

theorem logged_ok {t x : Tree} {s s'} (h : logged t s = .ok (x, s')) : x = t := by cases h; rfl

theorem isSym_atom {f : Tree} {n : Nat} (h : isSym f n = true) : f = ⟪n⟫ := by
  cases f with
  | atom m => simp [isSym, Kernel.eq, Kernel.atomN, Tree.eq] at h; rw [h]
  | cons a b => simp [isSym, Kernel.eq, Kernel.atomN, Tree.eq] at h

theorem ofBool_eq (b : Bool) : (ofBool b : Tree) = bool b := rfl

theorem look_sound : ∀ (n : Nat) {x a s v s'}, look n x a s = .ok (v, s') → Look x a v
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, x, a, s, v, s', h => by
    unfold look at h
    split at h
    · cases h
    · peel h with p h₁
      obtain ⟨r, rfl⟩ := car_ok h₁
      peel h with k h₂
      obtain ⟨w, rfl⟩ := car_ok h₂
      split at h
      · obtain ⟨_, e⟩ := cdr_ok h; cases e; exact .here ‹_›
      · obtain ⟨a', s₃, h₃, h⟩ := bind_ok h
        obtain ⟨_, e⟩ := cdr_ok h₃; cases e
        exact .there ((Bool.not_eq_true _).mp ‹¬ _›) (look_sound n h)

theorem sound_all : ∀ n : Nat,
    (∀ {e a s v s'}, ev n e a s = .ok (v, s') → D (.ev e a v)) ∧
    (∀ {r a s v s'}, evcon n r a s = .ok (v, s') → D (.con r a v)) ∧
    (∀ {ps r a b s v s'}, bindArgs n ps r a b s = .ok (v, s') → D (.bind ps r a b v))
  | 0 => by refine ⟨?_, ?_, ?_⟩ <;> (intros; rename_i h; cases h)
  | n + 1 => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := sound_all n
    refine ⟨fun {e a s v s'} h => ?_, fun {r a s v s'} h => ?_, fun {ps r a b s v s'} h => ?_⟩
    · unfold ev at h
      obtain ⟨_, h'⟩ := tick_ok h; clear h; have h := h'; clear h'
      split at h
      · cases e with
        | atom m => exact .var (look_sound _ h)
        | cons _ _ => simp [Kernel.atom, Tree.isAtom] at *
      peel h with f hf
      obtain ⟨r, rfl⟩ := car_ok hf
      peel h with z hr
      obtain ⟨_, e⟩ := cdr_ok hr; cases e
      split at h
      · split at h
        · obtain rfl := isSym_atom ‹_›
          obtain ⟨_, rfl⟩ := car_ok h; exact .quote
        split at h
        · obtain rfl := isSym_atom ‹_›
          exact .cond (ih₂ h)
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
          peel h with u hu
          peel h with z hl; obtain rfl := logged_ok hl
          cases h; exact .atom (ih₁ hu) rfl
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
          peel h with u hu
          peel h with z hl; obtain rfl := logged_ok hl
          obtain ⟨_, rfl⟩ := car_ok h; exact .car (ih₁ hu)
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
          peel h with u hu
          peel h with z hl; obtain rfl := logged_ok hl
          obtain ⟨_, rfl⟩ := cdr_ok h; exact .cdr (ih₁ hu)
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
          peel h with u hu
          peel h with z hl; obtain rfl := logged_ok hl
          peel h with z hr'; obtain ⟨_, e⟩ := cdr_ok hr'; cases e
          peel h with y hy; obtain ⟨_, rfl⟩ := car_ok hy
          peel h with w hw
          peel h with z hl; obtain rfl := logged_ok hl
          cases h; exact .cons (ih₁ hu) (ih₁ hw)
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
          peel h with u hu
          peel h with z hl; obtain rfl := logged_ok hl
          peel h with z hr'; obtain ⟨_, e⟩ := cdr_ok hr'; cases e
          peel h with y hy; obtain ⟨_, rfl⟩ := car_ok hy
          peel h with w hw
          peel h with z hl; obtain rfl := logged_ok hl
          cases h; exact .eq (ih₁ hu) (ih₁ hw) rfl
        · peel h with g hg
          cases f with
          | cons _ _ => simp [Kernel.atom, Tree.isAtom] at *
          | atom m =>
            refine .call ?_ (look_sound _ hg) (ih₁ h)
            simp [isSym, Kernel.eq, Kernel.atomN, Tree.eq, Sym.quote, Sym.cond, Sym.atom, Sym.car,
              Sym.cdr, Sym.cons, Sym.eq] at *
            omega
      · peel h with g hg; obtain ⟨_, rfl⟩ := car_ok hg
        peel h with z h₁; obtain ⟨_, e⟩ := cdr_ok h₁; cases e
        peel h with p hp; obtain ⟨_, rfl⟩ := car_ok hp
        peel h with z h₂; obtain ⟨_, e⟩ := cdr_ok h₂; cases e
        peel h with body hb; obtain ⟨_, rfl⟩ := car_ok hb
        split at h
        · obtain rfl := isSym_atom ‹_›
          exact .label (ih₁ h)
        split at h
        · obtain rfl := isSym_atom ‹_›
          peel h with b hb
          exact .lambda (ih₃ hb) (ih₁ h)
        · cases h
    · unfold evcon at h
      peel h with c hc; obtain ⟨_, rfl⟩ := car_ok hc
      peel h with p hp; obtain ⟨_, rfl⟩ := car_ok hp
      peel h with u hu
      peel h with z hl; obtain rfl := logged_ok hl
      split at h
      · peel h with z hr; obtain ⟨_, e⟩ := cdr_ok hr; cases e
        exact .conF (ih₁ hu) ‹_› (ih₂ h)
      · peel h with z hr; obtain ⟨_, e⟩ := cdr_ok hr; cases e
        peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
        exact .conT (ih₁ hu) ((Bool.not_eq_true _).mp ‹¬ _›) (ih₁ h)
    · unfold bindArgs at h
      split at h
      · cases h
        cases ps with
        | atom m => exact .bindNil
        | cons _ _ => simp [Kernel.atom, Tree.isAtom] at *
      · peel h with k hk; obtain ⟨_, rfl⟩ := car_ok hk
        peel h with x hx; obtain ⟨_, rfl⟩ := car_ok hx
        peel h with u hu
        peel h with z hl; obtain rfl := logged_ok hl
        peel h with z h₁; obtain ⟨_, e⟩ := cdr_ok h₁; cases e
        peel h with z h₂; obtain ⟨_, e⟩ := cdr_ok h₂; cases e
        exact .bindCons (ih₁ hu) (ih₃ h)

/-- `ev` が値を返したなら、その値は規則 `D` に従っている。 -/
theorem D.sound {n : Nat} {e a v : Tree} {s s'} (h : ev n e a s = .ok (v, s')) : D (.ev e a v) :=
  (sound_all n).1 h

/-! 逆向き -/

/-- どんな記録から始めても、`m` は値 `v` で成功する。 -/
def Ok (m : Run Tree Tree) (v : Tree) : Prop := ∀ s, ∃ s', m s = .ok (v, s')

theorem Ok.bind {m : Run Tree Tree} {k : Tree → Run Tree Tree} {u v} (h : Ok m u)
    (hk : Ok (k u) v) : Ok (m >>= k) v := by
  intro s
  obtain ⟨s₁, h₁⟩ := h s
  obtain ⟨s₂, h₂⟩ := hk s₁
  exact ⟨s₂, by rw [run_bind, h₁]; exact h₂⟩

theorem Ok.tick {k : Unit → Run Tree Tree} {v} (hk : Ok (k ()) v) : Ok (tick >>= k) v := by
  intro s; rw [run_bind]; exact hk _

theorem Ok.logged (v : Tree) : Ok (logged v) v := fun _ => ⟨_, rfl⟩
theorem Ok.pure (v : Tree) : Ok (Pure.pure v) v := fun _ => ⟨_, rfl⟩
theorem Ok.car (a b : Tree) : Ok (ofOpt (Kernel.car (a ∷ b))) a := fun _ => ⟨_, rfl⟩
theorem Ok.cdr (a b : Tree) : Ok (ofOpt (Kernel.cdr (a ∷ b))) b := fun _ => ⟨_, rfl⟩
theorem Ok.pos {b : Bool} {m m' : Run Tree Tree} {v} (hb : b = true) (h : Ok m v) :
    Ok (if b then m else m') v := by subst hb; exact h
theorem Ok.neg {b : Bool} {m m' : Run Tree Tree} {v} (hb : b = false) (h : Ok m' v) :
    Ok (if b then m else m') v := by subst hb; exact h

theorem look_complete {x a v : Tree} (h : Look x a v) : ∃ N, ∀ n ≥ N, Ok (look n x a) v := by
  induction h with
  | here hk =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Ok.neg rfl (.bind (.car _ _) (.bind (.car _ _) (.pos hk (.cdr _ _))))
  | there hk _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Ok.neg rfl (.bind (.car _ _) (.bind (.car _ _) (.neg hk (.bind (.cdr _ _)
      (ih n (by omega))))))

/-- `j` の計算は、`fuel` が `n` のとき成功する。 -/
def Runs (n : Nat) : Judg → Prop
  | .ev e a v => Ok (ev n e a) v
  | .con r a v => Ok (evcon n r a) v
  | .bind ps r a b v => Ok (bindArgs n ps r a b) v

macro "okstep" : tactic => `(tactic| repeat' first
  | assumption
  | exact Ok.logged _
  | exact Ok.pure _
  | exact Ok.car _ _
  | exact Ok.cdr _ _
  | refine Ok.tick ?_
  | refine Ok.pos (by first | rfl | assumption) ?_
  | refine Ok.neg (by first | rfl | assumption) ?_
  | refine Ok.bind (Ok.car _ _) ?_
  | refine Ok.bind (Ok.cdr _ _) ?_
  | refine Ok.bind (Ok.logged _) ?_
  | refine Ok.bind (by assumption) ?_)

/-- 規則 `D` に従うなら、十分大きいすべての `fuel` で `ev` は成功する。 -/
theorem D.complete {j : Judg} (h : D j) : ∃ N, ∀ n ≥ N, Runs n j := by
  have pred : ∀ {N n : Nat}, n ≥ N + 1 → ∃ m, n = m + 1 ∧ m ≥ N := fun {N n} h =>
    ⟨n - 1, by omega, by omega⟩
  induction h with
  | var h =>
    obtain ⟨N, h⟩ := look_complete h
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have := h n (by omega)
    unfold Runs ev; okstep
  | quote =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    unfold Runs ev; okstep
  | cond _ ih | car _ ih | cdr _ ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have := h n (by omega)
    unfold Runs at this ⊢; unfold ev; okstep
  | label _ ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have := h n (by omega)
    unfold Runs at this ⊢; unfold ev; okstep
  | atom _ e ih =>
    subst e
    obtain ⟨N, h⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have := h n (by omega)
    unfold Runs at this ⊢; unfold ev; okstep
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold ev; okstep
  | eq _ _ e ih₁ ih₂ =>
    subst e
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold ev; okstep
  | @call m r a g v hm hl _ ih =>
    obtain ⟨N₁, h₁⟩ := look_complete hl; obtain ⟨N₂, h₂⟩ := ih
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    have ne : ∀ k, 2 ≤ k → k ≤ 8 → isSym ⟪m⟫ k = false := by
      intro k _ _
      have : m ≠ k := by omega
      simp [isSym, Kernel.eq, Kernel.atomN, Tree.eq, this]
    have n2 := ne 2 (by omega) (by omega); have n3 := ne 3 (by omega) (by omega)
    have n4 := ne 4 (by omega) (by omega); have n5 := ne 5 (by omega) (by omega)
    have n6 := ne 6 (by omega) (by omega); have n7 := ne 7 (by omega) (by omega)
    have n8 := ne 8 (by omega) (by omega)
    unfold Runs at h₂ ⊢; unfold ev
    exact .tick (.neg rfl (.bind (.car _ _) (.bind (.cdr _ _) (.pos rfl
      (.neg n2 (.neg n8 (.neg n3 (.neg n5 (.neg n6 (.neg n7 (.neg n4 (.bind h₁ h₂))))))))))))
  | lambda _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold ev; okstep
  | conT _ hu _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold evcon
    exact .bind (.car _ _) (.bind (.car _ _) (.bind h₁ (.bind (.logged _)
      (.neg hu (.bind (.cdr _ _) (.bind (.car _ _) h₂))))))
  | conF _ hu _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold evcon
    exact .bind (.car _ _) (.bind (.car _ _) (.bind h₁ (.bind (.logged _)
      (.pos hu (.bind (.cdr _ _) h₂)))))
  | bindNil =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    unfold Runs bindArgs; okstep
  | bindCons _ _ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl, hn⟩ := pred hn
    have h₁ := h₁ n (by omega); have h₂ := h₂ n (by omega)
    unfold Runs at h₁ h₂ ⊢; unfold bindArgs; okstep

end sound

/-! ## Lisp で書いた eval -/

/-- Lisp で書いた eval が使う名前の番号。プログラム側の名前と重なっていてもよい。 -/
structure Names where
  (x y c a p r b e look evcon bind eval : Nat)
  /-- 12 個の名前は互いに異なる。 -/
  nodup : [x, y, c, a, p, r, b, e, look, evcon, bind, eval].Nodup
  /-- 函数の名前は、基本操作の名前ではない。 -/
  fresh : 8 < look ∧ 8 < evcon ∧ 8 < bind ∧ 8 < eval

/-- 並びからリストを作る。 -/
def L : List Tree → Tree := List.foldr .cons nil
def q (t : Tree) : Tree := L [⟪Sym.quote⟫, t]
def car' (t : Tree) : Tree := L [⟪Sym.car⟫, t]
def cdr' (t : Tree) : Tree := L [⟪Sym.cdr⟫, t]
def eq' (s t : Tree) : Tree := L [⟪Sym.eq⟫, s, t]
def cons' (s t : Tree) : Tree := L [⟪Sym.cons⟫, s, t]
def atom' (t : Tree) : Tree := L [⟪Sym.atom⟫, t]
def branches (bs : List (Tree × Tree)) : Tree := L (bs.map fun b => L [b.1, b.2])
def cond' (bs : List (Tree × Tree)) : Tree := ⟪Sym.cond⟫ ∷ branches bs
def lam' (ps : List Nat) (body : Tree) : Tree := L [⟪Sym.lambda⟫, L (ps.map Tree.atom), body]
def tt : Tree := q ⟪1⟫

namespace Names
variable (N : Names)

def lookB : Tree := cond' [
  (eq' (car' (car' ⟪N.y⟫)) ⟪N.x⟫, cdr' (car' ⟪N.y⟫)),
  (tt, L [⟪N.look⟫, ⟪N.x⟫, cdr' ⟪N.y⟫])]
def evconB : Tree := cond' [
  (eq' (L [⟪N.eval⟫, car' (car' ⟪N.c⟫), ⟪N.a⟫]) (q nil), L [⟪N.evcon⟫, cdr' ⟪N.c⟫, ⟪N.a⟫]),
  (tt, L [⟪N.eval⟫, car' (cdr' (car' ⟪N.c⟫)), ⟪N.a⟫])]
def bindB : Tree := cond' [
  (atom' ⟪N.p⟫, ⟪N.b⟫),
  (tt, L [⟪N.bind⟫, cdr' ⟪N.p⟫, cdr' ⟪N.r⟫, ⟪N.a⟫,
    cons' (cons' (car' ⟪N.p⟫) (L [⟪N.eval⟫, car' ⟪N.r⟫, ⟪N.a⟫])) ⟪N.b⟫])]
/-- eval のうち、先頭がアトムの式を扱う部分。 -/
def primB : Tree := cond' [
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.quote⟫), car' (cdr' ⟪N.e⟫)),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.cond⟫), L [⟪N.evcon⟫, cdr' ⟪N.e⟫, ⟪N.a⟫]),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.atom⟫), atom' (L [⟪N.eval⟫, car' (cdr' ⟪N.e⟫), ⟪N.a⟫])),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.car⟫), car' (L [⟪N.eval⟫, car' (cdr' ⟪N.e⟫), ⟪N.a⟫])),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.cdr⟫), cdr' (L [⟪N.eval⟫, car' (cdr' ⟪N.e⟫), ⟪N.a⟫])),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.cons⟫), cons' (L [⟪N.eval⟫, car' (cdr' ⟪N.e⟫), ⟪N.a⟫])
      (L [⟪N.eval⟫, car' (cdr' (cdr' ⟪N.e⟫)), ⟪N.a⟫])),
  (eq' (car' ⟪N.e⟫) (q ⟪Sym.eq⟫), eq' (L [⟪N.eval⟫, car' (cdr' ⟪N.e⟫), ⟪N.a⟫])
      (L [⟪N.eval⟫, car' (cdr' (cdr' ⟪N.e⟫)), ⟪N.a⟫])),
  (tt, L [⟪N.eval⟫, cons' (L [⟪N.look⟫, car' ⟪N.e⟫, ⟪N.a⟫]) (cdr' ⟪N.e⟫), ⟪N.a⟫])]
def evalB : Tree := cond' [
  (atom' ⟪N.e⟫, L [⟪N.look⟫, ⟪N.e⟫, ⟪N.a⟫]),
  (atom' (car' ⟪N.e⟫), N.primB),
  (eq' (car' (car' ⟪N.e⟫)) (q ⟪Sym.label⟫),
    L [⟪N.eval⟫, cons' (car' (cdr' (cdr' (car' ⟪N.e⟫)))) (cdr' ⟪N.e⟫),
      cons' (cons' (car' (cdr' (car' ⟪N.e⟫))) (car' ⟪N.e⟫)) ⟪N.a⟫]),
  (eq' (car' (car' ⟪N.e⟫)) (q ⟪Sym.lambda⟫),
    L [⟪N.eval⟫, car' (cdr' (cdr' (car' ⟪N.e⟫))),
      L [⟪N.bind⟫, car' (cdr' (car' ⟪N.e⟫)), cdr' ⟪N.e⟫, ⟪N.a⟫, ⟪N.a⟫]])]

/-- 4つの函数の定義。 -/
def lookD : Tree := lam' [N.x, N.y] N.lookB
def evconD : Tree := lam' [N.c, N.a] N.evconB
def bindD : Tree := lam' [N.p, N.r, N.a, N.b] N.bindB
def evalD : Tree := lam' [N.e, N.a] N.evalB

/-- プログラム `p` を、Lisp で書いた eval に渡す式。 -/
def onLisp (p : Tree) : Tree :=
  L [lam' [N.look, N.evcon, N.bind, N.eval] (L [⟪N.eval⟫, q p, q nil]),
     q N.lookD, q N.evconD, q N.bindD, q N.evalD]

/-- 環境 `H` から、4つの函数が見えている。 -/
structure Good (H : Tree) : Prop where
  look : Look ⟪N.look⟫ H N.lookD
  evcon : Look ⟪N.evcon⟫ H N.evconD
  bind : Look ⟪N.bind⟫ H N.bindD
  eval : Look ⟪N.eval⟫ H N.evalD

end Names

variable {N : Names}

theorem aeq {m n : Nat} (h : m ≠ n) : Tree.eq ⟪m⟫ ⟪n⟫ = false := by simp [Tree.eq, h]
theorem aeq' (n : Nat) : Tree.eq ⟪n⟫ ⟪n⟫ = true := by simp [Tree.eq]

theorem Good.ext {H : Tree} (G : N.Good H) {k : Nat} (v : Tree)
    (hk : k ≠ N.look ∧ k ≠ N.evcon ∧ k ≠ N.bind ∧ k ≠ N.eval) : N.Good ((⟪k⟫ ∷ v) ∷ H) :=
  ⟨.there (aeq hk.1) G.look, .there (aeq hk.2.1) G.evcon, .there (aeq hk.2.2.1) G.bind,
   .there (aeq hk.2.2.2) G.eval⟩

/-! 規則を、上の書き方に合わせて言い直したもの -/

theorem cond_ {bs : List (Tree × Tree)} {a v : Tree} (h : D (.con (branches bs) a v)) :
    D (.ev (cond' bs) a v) := .cond h
theorem skip {p x a v : Tree} {bs : List (Tree × Tree)} (h : D (.ev p a nil))
    (hr : D (.con (branches bs) a v)) : D (.con (branches ((p, x) :: bs)) a v) := .conF h rfl hr
theorem take {p x a v : Tree} {bs : List (Tree × Tree)} (h : D (.ev p a ⟪1⟫)) (hx : D (.ev x a v)) :
    D (.con (branches ((p, x) :: bs)) a v) := .conT h rfl hx
theorem q_ {x a : Tree} : D (.ev (q x) a x) := .quote
theorem otherwise {x a v : Tree} {bs : List (Tree × Tree)} (hx : D (.ev x a v)) :
    D (.con (branches ((tt, x) :: bs)) a v) := take q_ hx
theorem atom_ {x a u v : Tree} (h : D (.ev x a u)) (e : v = bool u.isAtom) :
    D (.ev (atom' x) a v) := .atom h e
theorem car_ {x a u w : Tree} (h : D (.ev x a (u ∷ w))) : D (.ev (car' x) a u) := .car h
theorem cdr_ {x a u w : Tree} (h : D (.ev x a (u ∷ w))) : D (.ev (cdr' x) a w) := .cdr h
theorem cons_ {x y a u w : Tree} (h₁ : D (.ev x a u)) (h₂ : D (.ev y a w)) :
    D (.ev (cons' x y) a (u ∷ w)) := .cons h₁ h₂
theorem eq_ {x y a u w v : Tree} (h₁ : D (.ev x a u)) (h₂ : D (.ev y a w))
    (e : v = bool (Tree.eq u w)) : D (.ev (eq' x y) a v) := .eq h₁ h₂ e

theorem call2 {f p₁ p₂ : Nat} {body x₁ x₂ H v : Tree} (v₁ v₂ : Tree) (hf : 8 < f)
    (hl : Look ⟪f⟫ H (lam' [p₁, p₂] body)) (h₁ : D (.ev x₁ H v₁)) (h₂ : D (.ev x₂ H v₂))
    (hb : D (.ev body ((⟪p₂⟫ ∷ v₂) ∷ (⟪p₁⟫ ∷ v₁) ∷ H) v)) :
    D (.ev (L [⟪f⟫, x₁, x₂]) H v) :=
  .call (.inr hf) hl (.lambda (.bindCons h₁ (.bindCons h₂ .bindNil)) hb)

theorem call4 {f p₁ p₂ p₃ p₄ : Nat} {body x₁ x₂ x₃ x₄ H v : Tree} (v₁ v₂ v₃ v₄ : Tree) (hf : 8 < f)
    (hl : Look ⟪f⟫ H (lam' [p₁, p₂, p₃, p₄] body))
    (h₁ : D (.ev x₁ H v₁)) (h₂ : D (.ev x₂ H v₂)) (h₃ : D (.ev x₃ H v₃)) (h₄ : D (.ev x₄ H v₄))
    (hb : D (.ev body ((⟪p₄⟫ ∷ v₄) ∷ (⟪p₃⟫ ∷ v₃) ∷ (⟪p₂⟫ ∷ v₂) ∷ (⟪p₁⟫ ∷ v₁) ∷ H) v)) :
    D (.ev (L [⟪f⟫, x₁, x₂, x₃, x₄]) H v) :=
  .call (.inr hf) hl
    (.lambda (.bindCons h₁ (.bindCons h₂ (.bindCons h₃ (.bindCons h₄ .bindNil)))) hb)

theorem var0 {k : Nat} {v H : Tree} : D (.ev ⟪k⟫ ((⟪k⟫ ∷ v) ∷ H) v) := .var (.here (aeq' k))
theorem var1 {k j : Nat} {w v H : Tree} (h : j ≠ k) :
    D (.ev ⟪k⟫ ((⟪j⟫ ∷ w) ∷ (⟪k⟫ ∷ v) ∷ H) v) := .var (.there (aeq h) (.here (aeq' k)))

/-! ### 環境を探す函数 look -/

theorem host_look {x a v : Tree} (h : Look x a v) : ∀ {H}, N.Good H →
    D (.ev N.lookB ((⟪N.y⟫ ∷ a) ∷ (⟪N.x⟫ ∷ x) ∷ H) v) := by
  have nd := N.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
  have yx : N.y ≠ N.x := by grind
  induction h with
  | here hk =>
    intro H G
    exact cond_ (take (eq_ (car_ (car_ var0)) (var1 yx) (by rw [hk]; rfl)) (cdr_ (car_ var0)))
  | @there k x w r v hk _ ih =>
    intro H G
    have G' := Good.ext (Good.ext G (k := N.x) x (by grind)) (k := N.y) ((k ∷ w) ∷ r) (by grind)
    exact cond_ (skip (eq_ (car_ (car_ var0)) (var1 yx) (by rw [hk]; rfl))
      (otherwise (call2 x r N.fresh.1 G'.look (var1 yx) (cdr_ var0) (ih G'))))

/-! ### 本体 -/

/-- 規則 `j` が成り立つとき、Lisp で書いた函数が同じ答えに着く、という主張。 -/
def Host (N : Names) : Judg → Prop
  | .ev e a v => ∀ {H}, N.Good H → D (.ev N.evalB ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ e) ∷ H) v)
  | .con r a v => ∀ {H}, N.Good H → D (.ev N.evconB ((⟪N.a⟫ ∷ a) ∷ (⟪N.c⟫ ∷ r) ∷ H) v)
  | .bind ps r a b v => ∀ {H}, N.Good H →
      D (.ev N.bindB ((⟪N.b⟫ ∷ b) ∷ (⟪N.a⟫ ∷ a) ∷ (⟪N.r⟫ ∷ r) ∷ (⟪N.p⟫ ∷ ps) ∷ H) v)

/-- 先頭が名前 `n` の式では、primB に進む。 -/
theorem to_prim {n : Nat} {r a H v : Tree} (ae : N.a ≠ N.e)
    (h : D (.ev N.primB ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ ⟪n⟫ ∷ r) ∷ H) v)) :
    D (.ev N.evalB ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ ⟪n⟫ ∷ r) ∷ H) v) :=
  cond_ (skip (atom_ (var1 ae) rfl) (take (atom_ (car_ (var1 ae)) rfl) h))

/-- `(eq (car e) 'k)` の判定。 -/
theorem test {n : Nat} {r a H : Tree} (ae : N.a ≠ N.e) (k : Nat) :
    D (.ev (eq' (car' ⟪N.e⟫) (q ⟪k⟫)) ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ ⟪n⟫ ∷ r) ∷ H)
      (bool (Tree.eq ⟪n⟫ ⟪k⟫))) := eq_ (car_ (var1 ae)) q_ rfl

theorem host {j : Judg} (h : D j) : Host N j := by
  have nd := N.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
  have ae : N.a ≠ N.e := by grind
  have ac : N.a ≠ N.c := by grind
  obtain ⟨f₁, f₂, f₃, f₄⟩ := N.fresh
  have GE : ∀ {H e a}, N.Good H → N.Good ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ e) ∷ H) := fun {_ e a} G =>
    Good.ext (Good.ext G (k := N.e) e (by grind)) (k := N.a) a (by grind)
  have GC : ∀ {H e a}, N.Good H → N.Good ((⟪N.a⟫ ∷ a) ∷ (⟪N.c⟫ ∷ e) ∷ H) := fun {_ e a} G =>
    Good.ext (Good.ext G (k := N.c) e (by grind)) (k := N.a) a (by grind)
  induction h with
  | @var n a v hl =>
    intro H G
    exact cond_ (take (atom_ (var1 ae) rfl)
      (call2 _ _ f₁ (GE G).look (var1 ae) var0 (host_look hl (GE G))))
  | quote =>
    intro H G
    exact to_prim ae (cond_ (take (test ae _) (car_ (cdr_ (var1 ae)))))
  | cond _ ih =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (take (test ae _)
      (call2 _ _ f₂ (GE G).evcon (cdr_ (var1 ae)) var0 (ih (GE G))))))
  | atom _ e ih =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (skip (test ae _) (take (test ae _)
      (atom_ (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (var1 ae))) var0 (ih (GE G))) e)))))
  | car _ ih =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (skip (test ae _) (skip (test ae _) (take (test ae _)
      (car_ (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (var1 ae))) var0 (ih (GE G)))))))))
  | cdr _ ih =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (skip (test ae _) (skip (test ae _)
      (skip (test ae _) (take (test ae _)
      (cdr_ (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (var1 ae))) var0 (ih (GE G))))))))))
  | cons _ _ ih₁ ih₂ =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (skip (test ae _) (skip (test ae _)
      (skip (test ae _) (skip (test ae _) (take (test ae _)
      (cons_ (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (var1 ae))) var0 (ih₁ (GE G)))
        (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (cdr_ (var1 ae)))) var0 (ih₂ (GE G)))))))))))
  | eq _ _ e ih₁ ih₂ =>
    intro H G
    exact to_prim ae (cond_ (skip (test ae _) (skip (test ae _) (skip (test ae _)
      (skip (test ae _) (skip (test ae _) (skip (test ae _) (take (test ae _)
      (eq_ (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (var1 ae))) var0 (ih₁ (GE G)))
        (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (cdr_ (var1 ae)))) var0 (ih₂ (GE G))) e)))))))))
  | @call n r a g v hn hl _ ih =>
    intro H G
    have t : ∀ k, 2 ≤ k → k ≤ 8 → D (.ev (eq' (car' ⟪N.e⟫) (q ⟪k⟫))
        ((⟪N.a⟫ ∷ a) ∷ (⟪N.e⟫ ∷ ⟪n⟫ ∷ r) ∷ H) nil) := fun k _ _ => by
      have := test (N := N) (n := n) (r := r) (a := a) (H := H) ae k
      rwa [aeq (show n ≠ k by clear nd; omega)] at this
    exact to_prim ae (cond_ (skip (t 2 (by omega) (by omega)) (skip (t 8 (by omega) (by omega))
      (skip (t 3 (by omega) (by omega)) (skip (t 5 (by omega) (by omega))
      (skip (t 6 (by omega) (by omega)) (skip (t 7 (by omega) (by omega))
      (skip (t 4 (by omega) (by omega)) (otherwise
      (call2 _ _ f₄ (GE G).eval
        (cons_ (call2 _ _ f₁ (GE G).look (car_ (var1 ae)) var0 (host_look hl (GE G)))
          (cdr_ (var1 ae))) var0 (ih (GE G))))))))))))
  | label _ ih =>
    intro H G
    exact cond_ (skip (atom_ (var1 ae) rfl) (skip (atom_ (car_ (var1 ae)) rfl)
      (take (eq_ (car_ (car_ (var1 ae))) q_ rfl)
      (call2 _ _ f₄ (GE G).eval
        (cons_ (car_ (cdr_ (cdr_ (car_ (var1 ae))))) (cdr_ (var1 ae)))
        (cons_ (cons_ (car_ (cdr_ (car_ (var1 ae)))) (car_ (var1 ae))) var0)
        (ih (GE G))))))
  | lambda _ _ ih₁ ih₂ =>
    intro H G
    exact cond_ (skip (atom_ (var1 ae) rfl) (skip (atom_ (car_ (var1 ae)) rfl)
      (skip (eq_ (car_ (car_ (var1 ae))) q_ rfl)
      (take (eq_ (car_ (car_ (var1 ae))) q_ rfl)
      (call2 _ _ f₄ (GE G).eval (car_ (cdr_ (cdr_ (car_ (var1 ae)))))
        (call4 _ _ _ _ f₃ (GE G).bind (car_ (cdr_ (car_ (var1 ae)))) (cdr_ (var1 ae)) var0 var0
          (ih₁ (GE G)))
        (ih₂ (GE G)))))))
  | conT _ hu _ ih₁ ih₂ =>
    intro H G
    exact cond_ (skip (eq_ (call2 _ _ f₄ (GC G).eval (car_ (car_ (var1 ac))) var0 (ih₁ (GC G)))
        q_ (by rw [hu]; rfl))
      (otherwise (call2 _ _ f₄ (GC G).eval (car_ (cdr_ (car_ (var1 ac)))) var0 (ih₂ (GC G)))))
  | conF _ hu _ ih₁ ih₂ =>
    intro H G
    exact cond_ (take (eq_ (call2 _ _ f₄ (GC G).eval (car_ (car_ (var1 ac))) var0 (ih₁ (GC G)))
        q_ (by rw [hu]; rfl))
      (call2 _ _ f₂ (GC G).evcon (cdr_ (var1 ac)) var0 (ih₂ (GC G))))
  | @bindNil n r a b =>
    intro H G
    have vp : D (.ev ⟪N.p⟫ ((⟪N.b⟫ ∷ b) ∷ (⟪N.a⟫ ∷ a) ∷ (⟪N.r⟫ ∷ r) ∷ (⟪N.p⟫ ∷ ⟪n⟫) ∷ H) ⟪n⟫) :=
      .var (.there (aeq (by grind)) (.there (aeq (by grind)) (.there (aeq (by grind))
        (.here (aeq' _)))))
    exact cond_ (take (atom_ vp rfl) var0)
  | @bindCons k ps x r a b u v _ _ ih₁ ih₂ =>
    intro H G
    have G' := Good.ext (Good.ext (Good.ext (Good.ext G (k := N.p) (k ∷ ps) (by grind))
      (k := N.r) (x ∷ r) (by grind)) (k := N.a) a (by grind)) (k := N.b) b (by grind)
    have vp : D (.ev ⟪N.p⟫ ((⟪N.b⟫ ∷ b) ∷ (⟪N.a⟫ ∷ a) ∷ (⟪N.r⟫ ∷ x ∷ r) ∷ (⟪N.p⟫ ∷ k ∷ ps) ∷ H)
        (k ∷ ps)) :=
      .var (.there (aeq (by grind)) (.there (aeq (by grind)) (.there (aeq (by grind))
        (.here (aeq' _)))))
    have vr : D (.ev ⟪N.r⟫ ((⟪N.b⟫ ∷ b) ∷ (⟪N.a⟫ ∷ a) ∷ (⟪N.r⟫ ∷ x ∷ r) ∷ (⟪N.p⟫ ∷ k ∷ ps) ∷ H)
        (x ∷ r)) :=
      .var (.there (aeq (by grind)) (.there (aeq (by grind)) (.here (aeq' _))))
    have va := var1 (k := N.a) (j := N.b) (w := b) (v := a)
      (H := (⟪N.r⟫ ∷ x ∷ r) ∷ (⟪N.p⟫ ∷ k ∷ ps) ∷ H) (by grind)
    exact cond_ (skip (atom_ vp rfl) (otherwise
      (call4 _ _ _ _ f₃ G'.bind (cdr_ vp) (cdr_ vr) va
        (cons_ (cons_ (car_ vp) (call2 _ _ f₄ G'.eval (car_ vr) va (ih₁ G'))) var0)
        (ih₂ G'))))

/-- 規則の形での主定理。 -/
theorem onLisp_D {p v : Tree} (h : D (.ev p nil v)) : D (.ev (N.onLisp p) nil v) := by
  have nd := N.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
  have G : N.Good ((⟪N.eval⟫ ∷ N.evalD) ∷ (⟪N.bind⟫ ∷ N.bindD) ∷ (⟪N.evcon⟫ ∷ N.evconD) ∷
      (⟪N.look⟫ ∷ N.lookD) ∷ nil) :=
    ⟨.there (aeq (by grind)) (.there (aeq (by grind)) (.there (aeq (by grind)) (.here (aeq' _)))),
     .there (aeq (by grind)) (.there (aeq (by grind)) (.here (aeq' _))),
     .there (aeq (by grind)) (.here (aeq' _)),
     .here (aeq' _)⟩
  exact .lambda (.bindCons q_ (.bindCons q_ (.bindCons q_ (.bindCons q_ .bindNil))))
    (call2 _ _ N.fresh.2.2.2 G.eval q_ q_ (host h G))

/-- **主定理（普通の対）。** `p` を直接評価して値 `v` が得られるなら、Lisp で書いた eval に
`p` を評価させても `v` が得られる。十分大きい、どの `fuel` でも成り立つ。 -/
theorem onLisp_correct (N : Names) {n : Nat} {p v : Tree} {s s' : Log Tree}
    (h : ev n p nil s = .ok (v, s')) :
    ∃ M, ∀ m ≥ M, ∀ t, ∃ t', ev m (N.onLisp p) nil t = .ok (v, t') := by
  obtain ⟨M, hM⟩ := (onLisp_D (N := N) (D.sound h)).complete
  exact ⟨M, hM⟩

/-- **主定理（多項式）。** 多項式の上で評価しても、同じ値の多項式が得られる。 -/
theorem onLisp_correct_poly (N : Names) {n : Nat} {p v : Tree} {s s' : Log Tree}
    (h : ev n p nil s = .ok (v, s')) :
    ∃ M, ∀ m ≥ M, ∃ t', ev m (N.onLisp p).toPoly [] {} = .ok (v.toPoly, t') := by
  obtain ⟨M, hM⟩ := onLisp_correct N h
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨t', ht⟩ := hM m hm {}
  exact ⟨t'.toPoly, ev_toPoly ht⟩

end ImagpartLisp.SelfEval
