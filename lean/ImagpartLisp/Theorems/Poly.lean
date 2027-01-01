import ImagpartLisp.Kernel
/-!
# 多項式の代数法則（証明）

`docs/complex-lisp.md` の「代数的設計」の主張を、すべての多項式・すべての木について証明する。
値についての式は、任意の可換環 `R` の任意の点 `z` で成り立つ形で述べる。
-/
namespace ImagpartLisp.Poly
open Lean.Grind (CommRing Semiring)

/-! ## 並び（merge）についての補題 -/

theorem filterMap_merge_left {φ : α → Option β} {le : α → α → Bool} :
    ∀ (xs ys : List α), (∀ y ∈ ys, φ y = none) →
      (xs.merge ys le).filterMap φ = xs.filterMap φ
  | [], ys, h => by simp [List.filterMap_eq_nil_iff]; exact h
  | xs, [], _ => by simp
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · simp only [List.filterMap_cons, filterMap_merge_left xs (y :: ys) h]
    · rw [List.filterMap_cons, h y (by simp)]
      exact filterMap_merge_left (x :: xs) ys fun z hz => h z (by simp [hz])
termination_by xs ys => xs.length + ys.length

theorem filterMap_merge_right {φ : α → Option β} {le : α → α → Bool} :
    ∀ (xs ys : List α), (∀ x ∈ xs, φ x = none) →
      (xs.merge ys le).filterMap φ = ys.filterMap φ
  | [], ys, _ => by simp
  | xs, [], h => by simp [List.filterMap_eq_nil_iff]; exact h
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · rw [List.filterMap_cons, h x (by simp)]
      exact filterMap_merge_right xs (y :: ys) fun z hz => h z (by simp [hz])
    · simp only [List.filterMap_cons, filterMap_merge_right (x :: xs) ys h]
termination_by xs ys => xs.length + ys.length

/-! ## 組み立てと分解 -/

theorem oddPart_up1 (f : Poly) : (up 1 f).filterMap oddPart = f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    have h1 : (2 * t.1 + 1) % 2 = 1 := by omega
    have h2 : (2 * t.1 + 1) / 2 = t.1 := by omega
    simp only [up, List.map_cons, List.filterMap_cons, oddPart, h1, h2, ite_true] at ih ⊢
    rw [ih]

theorem evenPart_up2 (g : Poly) : (up 2 g).filterMap evenPart = g := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    have h1 : (2 * t.1 + 2) % 2 = 0 ∧ 2 * t.1 + 2 ≠ 0 := by omega
    have h2 : (2 * t.1 + 2) / 2 - 1 = t.1 := by omega
    simp only [up, List.map_cons, List.filterMap_cons, evenPart, h1, h2] at ih ⊢
    simp [ih]

theorem oddPart_up2 (g : Poly) : ∀ y ∈ up 2 g, oddPart y = none := by
  simp only [up, List.mem_map, forall_exists_index, and_imp]
  rintro y t _ rfl
  simp [oddPart]

theorem evenPart_up1 (f : Poly) : ∀ y ∈ up 1 f, evenPart y = none := by
  simp only [up, List.mem_map, forall_exists_index, and_imp]
  rintro y t _ rfl
  simp [evenPart]

theorem car_node (c : Int) (f g : Poly) : car (node c f g) = f := by
  have h0 : oddPart (0, c) = none := by simp [oddPart]
  rw [car, node, List.filterMap_cons, h0]
  simp only [filterMap_merge_left _ _ (oddPart_up2 g), oddPart_up1]

theorem cdr_node (c : Int) (f g : Poly) : cdr (node c f g) = g := by
  have h0 : evenPart (0, c) = none := by simp [evenPart]
  rw [cdr, node, List.filterMap_cons, h0]
  simp only [filterMap_merge_right _ _ (evenPart_up1 f), evenPart_up2]

/-- car(cons(f, g)) = f -/
@[simp] theorem car_cons (f g : Poly) : car (cons f g) = f := car_node 1 f g
/-- cdr(cons(f, g)) = g -/
@[simp] theorem cdr_cons (f g : Poly) : cdr (cons f g) = g := cdr_node 1 f g

@[simp] theorem coeff_node_zero (c : Int) (f g : Poly) : coeff (node c f g) 0 = c := by
  simp [node, coeff]

@[simp] theorem atom_cons (f g : Poly) : atom (cons f g) = false := by
  simp [atom, cons]

@[simp] theorem atom_atomN (n : Nat) : atom (atomN n) = true := by
  unfold atom atomN; split <;> simp [coeff]

/-- cons は単射。 -/
theorem cons_inj {f g f' g' : Poly} : cons f g = cons f' g' ↔ f = f' ∧ g = g' :=
  ⟨fun h => ⟨by simpa using congrArg car h, by simpa using congrArg cdr h⟩,
   fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

theorem atomN_inj {m n : Nat} (h : atomN m = atomN n) : m = n := by
  unfold atomN at h; split at h <;> split at h <;> simp_all <;> omega

/-! ## 係数：「多項式として等しい」ことの正確な意味 -/

theorem coeff_merge_left {n : Nat} {le : Nat × Int → Nat × Int → Bool} :
    ∀ (xs ys : Poly), (∀ y ∈ ys, y.1 ≠ n) → coeff (xs.merge ys le) n = coeff xs n
  | [], [], _ => by simp
  | [], y :: ys, h => by
    have := coeff_merge_left (n := n) (le := le) [] ys fun z hz => h z (by simp [hz])
    have hy := h y (by simp)
    simp_all [coeff]
  | xs, [], _ => by simp
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · simp only [coeff, coeff_merge_left xs (y :: ys) h]
    · have hy := h y (by simp)
      simp only [coeff, ite_eq_right hy]
      exact coeff_merge_left (x :: xs) ys fun z hz => h z (by simp [hz])
termination_by xs ys => xs.length + ys.length

theorem coeff_merge_right {n : Nat} {le : Nat × Int → Nat × Int → Bool} :
    ∀ (xs ys : Poly), (∀ x ∈ xs, x.1 ≠ n) → coeff (xs.merge ys le) n = coeff ys n
  | [], ys, _ => by simp
  | x :: xs, [], h => by
    have := coeff_merge_right (n := n) (le := le) xs [] fun z hz => h z (by simp [hz])
    have hx := h x (by simp)
    simp_all [coeff]
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons]
    split
    · have hx := h x (by simp)
      simp only [coeff, ite_eq_right hx]
      exact coeff_merge_right xs (y :: ys) fun z hz => h z (by simp [hz])
    · simp only [coeff, coeff_merge_right (x :: xs) ys h]
termination_by xs ys => xs.length + ys.length

theorem coeff_up (d : Nat) (f : Poly) (n : Nat) : coeff (up d f) (2 * n + d) = coeff f n := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    have : (2 * t.1 + d = 2 * n + d) ↔ t.1 = n := by omega
    simp only [up, List.map_cons, coeff, this] at ih ⊢
    rw [ih]

theorem coeff_node_odd (c : Int) (f g : Poly) (n : Nat) :
    coeff (node c f g) (2 * n + 1) = coeff f n := by
  have h0 : ¬ (0 = 2 * n + 1) := by omega
  rw [node, coeff, ite_eq_right h0, coeff_merge_left, coeff_up]
  simp only [up, List.mem_map, forall_exists_index, and_imp]
  rintro y t _ rfl; simp only; omega

theorem coeff_node_even (c : Int) (f g : Poly) (n : Nat) :
    coeff (node c f g) (2 * n + 2) = coeff g n := by
  have h0 : ¬ (0 = 2 * n + 2) := by omega
  rw [node, coeff, ite_eq_right h0, coeff_merge_right, coeff_up]
  simp only [up, List.mem_map, forall_exists_index, and_imp]
  rintro y t _ rfl; simp only; omega

/-! ## 値：定義式と、偶部・奇部 -/
section Eval
variable {R : Type u} [CommRing R]

/-- 点 `z` での値 `h(z) = Σ c z^e`。 -/
def eval (h : Poly) (z : R) : R := h.foldr (fun t s => t.2 • z ^ t.1 + s) 0

@[simp] theorem eval_nil (z : R) : eval [] z = 0 := rfl
theorem eval_cons (t : Nat × Int) (h : Poly) (z : R) :
    eval (t :: h) z = t.2 • z ^ t.1 + eval h z := rfl

theorem eval_append (f g : Poly) (z : R) : eval (f ++ g) z = eval f z + eval g z := by
  induction f with
  | nil => simp; grind
  | cons t f ih => rw [List.cons_append, eval_cons, eval_cons, ih]; grind

theorem eval_perm {f g : Poly} (h : f.Perm g) (z : R) : eval f z = eval g z := by
  induction h with
  | nil => rfl
  | cons t _ ih => rw [eval_cons, eval_cons, ih]
  | swap s t l => simp only [eval_cons]; grind
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem pow_up (z : R) (d : Nat) : ∀ e : Nat, z ^ (2 * e + d) = z ^ d * (z * z) ^ e
  | 0 => by simp [Semiring.pow_zero]; grind
  | e + 1 => by
    have h : 2 * (e + 1) + d = (2 * e + d) + 1 + 1 := by omega
    rw [h, Semiring.pow_succ, Semiring.pow_succ, pow_up z d e, Semiring.pow_succ]
    grind

theorem eval_up (d : Nat) (f : Poly) (z : R) : eval (up d f) z = z ^ d * eval f (z * z) := by
  induction f with
  | nil => simp [up]; grind
  | cons t f ih =>
    rw [up, List.map_cons, eval_cons, eval_cons, ← up, ih]
    simp only [pow_up]
    grind

theorem eval_node (c : Int) (f g : Poly) (z : R) :
    eval (node c f g) z = c • (1 : R) + z * (eval f (z * z) + z * eval g (z * z)) := by
  rw [node, eval_cons, eval_perm (List.merge_perm_append _), eval_append, eval_up, eval_up]
  simp only [Semiring.pow_zero]
  grind

/-- 定義式：cons(f,g)(z) = 1 + z ( f(z²) + z g(z²) ) -/
theorem eval_cons_eq (f g : Poly) (z : R) :
    eval (cons f g) z = 1 + z * (eval f (z * z) + z * eval g (z * z)) := by
  rw [cons, eval_node]; grind

/-- 奇数次の項だけを取り出すと car：h(z) - h(-z) = 2z · car(h)(z²)。
割り算を払った形で、`(k(z)+k(-z))/2 = car(h)(z²)`, `k(z) = (h(z)-1)/z` と同じ。 -/
theorem eval_car (f g : Poly) (z : R) :
    eval (cons f g) z - eval (cons f g) (-z) = 2 * z * eval (car (cons f g)) (z * z) := by
  have h : -z * -z = z * z := by grind
  rw [car_cons, eval_cons_eq, eval_cons_eq, h]; grind

/-- 偶数次の項だけを取り出すと cdr：h(z) + h(-z) - 2 = 2z² · cdr(h)(z²)。 -/
theorem eval_cdr (f g : Poly) (z : R) :
    eval (cons f g) z + eval (cons f g) (-z) - 2 = 2 * (z * z) * eval (cdr (cons f g)) (z * z) := by
  have h : -z * -z = z * z := by grind
  rw [cdr_cons, eval_cons_eq, eval_cons_eq, h]; grind

/-- 無限リスト h = cons(nil, h) の有限近似：1 + z² h(z²) を繰り返す。 -/
theorem eval_cons_nil (g : Poly) (z : R) : eval (cons [] g) z = 1 + z * z * eval g (z * z) := by
  rw [eval_cons_eq, eval_nil]; grind

end Eval

/-! ## 次数 -/

theorem deg_ge (h : Poly) : -1 ≤ deg h := by
  induction h with
  | nil => simp [deg]
  | cons t h ih => simp only [deg, List.foldr_cons] at ih ⊢; omega

theorem deg_cons_list (t : Nat × Int) (h : Poly) : deg (t :: h) = max (t.1 : Int) (deg h) := rfl

theorem deg_append (f g : Poly) : deg (f ++ g) = max (deg f) (deg g) := by
  induction f with
  | nil => have := deg_ge g; simp [deg] at this ⊢; omega
  | cons t f ih => rw [List.cons_append, deg_cons_list, deg_cons_list, ih]; omega

theorem deg_perm {f g : Poly} (h : f.Perm g) : deg f = deg g := by
  induction h with
  | nil => rfl
  | cons t _ ih => rw [deg_cons_list, deg_cons_list, ih]
  | swap s t l => simp only [deg_cons_list]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem deg_up (d : Nat) (f : Poly) : max (deg (up d f)) ((d : Int) - 2) = max (2 * deg f + d) (-1) := by
  induction f with
  | nil => simp [up, deg]; omega
  | cons t f ih =>
    simp only [up, List.map_cons, deg_cons_list] at ih ⊢
    have := deg_ge (List.map (fun t => (2 * t.1 + d, t.2)) f)
    have := deg_ge f
    omega

/-- deg cons(f,g) = max(2 deg f + 1, 2 deg g + 2, 0) -/
theorem deg_cons (f g : Poly) : deg (cons f g) = max (max (2 * deg f + 1) (2 * deg g + 2)) 0 := by
  rw [cons, node, deg_cons_list, deg_perm (List.merge_perm_append _), deg_append]
  have h1 := deg_up 1 f
  have h2 := deg_up 2 g
  have := deg_ge f; have := deg_ge g
  have := deg_ge (up 1 f); have := deg_ge (up 2 g)
  simp only at h1 h2 ⊢
  omega

/-- 分解は必ず終わる：成分の次数は真に小さい。 -/
theorem deg_lt_cons (f g : Poly) : deg f < deg (cons f g) ∧ deg g < deg (cons f g) := by
  have := deg_ge f; have := deg_ge g
  rw [deg_cons]; omega

/-! ## 計算が止まることに使う補題：取り出すと項が減る -/

theorem length_filterMap_lt {φ : α → Option β} {l : List α} {a : α} (ha : a ∈ l) (h : φ a = none) :
    (l.filterMap φ).length < l.length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have hle := List.length_filterMap_le φ l
    rw [List.filterMap_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; simp only [List.length_cons]; omega
    · have := ih ha
      split <;> simp only [List.length_cons] <;> omega

theorem mem_of_coeff_ne {h : Poly} {n : Nat} (hc : coeff h n ≠ 0) : ∃ c, (n, c) ∈ h := by
  induction h with
  | nil => exact absurd rfl hc
  | cons t h ih =>
    obtain ⟨e, c⟩ := t
    by_cases he : e = n
    · exact ⟨c, by simp [he]⟩
    · simp only [coeff, ite_eq_right he] at hc
      obtain ⟨c', h'⟩ := ih hc
      exact ⟨c', by simp [h']⟩

theorem length_car_lt {h : Poly} (ht : coeff h 0 ≠ 0) : (car h).length < h.length := by
  obtain ⟨c, hc⟩ := mem_of_coeff_ne ht
  exact length_filterMap_lt hc (by simp [oddPart])

theorem length_cdr_lt {h : Poly} (ht : coeff h 0 ≠ 0) : (cdr h).length < h.length := by
  obtain ⟨c, hc⟩ := mem_of_coeff_ne ht
  exact length_filterMap_lt hc (by simp [evenPart])

end ImagpartLisp.Poly
