(* 整数を成分とする複素数で、c = -1 がマンデルブロ集合に属することを示す *)
Require Import ZArith Lia.
Open Scope Z_scope.
Definition C := (Z * Z)%type.
Definition add (a b : C) : C := (fst a + fst b, snd a + snd b).
Definition mul (a b : C) : C :=
  (fst a * fst b - snd a * snd b, fst a * snd b + snd a * fst b).
Definition nil : C := (0, 0).
Definition cons (c f g : C) : C := add (mul f g) c.

(* x -> (x . x) を n 回 *)
Fixpoint T (c : C) (n : nat) : C :=
  match n with O => nil | S k => cons c (T c k) (T c k) end.

Definition norm2 (a : C) : Z := fst a * fst a + snd a * snd a.
Definition inM (c : C) : Prop := exists B, forall n, norm2 (T c n) <= B.

Lemma orbit : forall n, T (-1,0) n = (0,0) \/ T (-1,0) n = (-1,0).
Proof.
  induction n as [|n [H|H]]; simpl.
  - left; reflexivity.
  - right; rewrite H; reflexivity.
  - left; rewrite H; reflexivity.
Qed.

Theorem minus_one_in_M : inM (-1,0).
Proof.
  exists 1. intro n. destruct (orbit n) as [H|H]; rewrite H; unfold norm2; simpl; lia.
Qed.
Print Assumptions minus_one_in_M.
