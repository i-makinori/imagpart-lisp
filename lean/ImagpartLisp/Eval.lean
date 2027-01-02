import ImagpartLisp.Syntax
/-!
# 土台の eval（基本操作しか使わない）

第1引数 `fuel` は再帰の深さの上限である。Lean の函数は必ず停止しなければならないので付けてある。
十分大きければ答えに影響しない（`Theorems/SelfEval.lean` の `D.complete`）。
-/
namespace ImagpartLisp
open Kernel

inductive Err (V : Type) where
  /-- 環境に無い名前。 -/
  | unbound (x : V)
  /-- 評価できない形の式。 -/
  | syntax (e : V)
  /-- アトムの car / cdr。 -/
  | notPair
  | outOfFuel

/-- 実行の記録：歩数と、（求められたときは）eval が返した値の列。新しいものが先頭。 -/
structure Log (V : Type) where
  steps : Nat := 0
  keep : Bool := false
  trace : List V := []

abbrev Run (V α : Type) := StateT (Log V) (Except (Err V)) α

section
variable {V : Type} [Kernel V]

def ofOpt (o : Option V) : Run V V := fun s =>
  match o with
  | some v => .ok (v, s)
  | none => .error .notPair

def tick : Run V Unit := fun s => .ok ((), { s with steps := s.steps + 1 })

def logged (v : V) : Run V V := fun s =>
  .ok (v, if s.keep then { s with trace := v :: s.trace } else s)

def fail {α} (e : Err V) : Run V α := fun _ => .error e

def nil : V := atomN 0
def ofBool (b : Bool) : V := if b then atomN Sym.t else nil
/-- `f` は番号 `n` の名前か。 -/
def isSym (f : V) (n : Nat) : Bool := Kernel.eq f (atomN n)

/-- 環境 `a`（(名前 . 値) のリスト）から `x` の値を探す。 -/
def look : Nat → V → V → Run V V
  | 0, _, _ => fail .outOfFuel
  | n + 1, x, a =>
    if atom a then fail (.unbound x) else do
      let p ← ofOpt (car a)
      let k ← ofOpt (car p)
      if Kernel.eq k x then ofOpt (cdr p) else do
        let a' ← ofOpt (cdr a)
        look n x a'

mutual
/-- 環境 `a` のもとで式 `e` を評価する。 -/
def ev : Nat → V → V → Run V V
  | 0, _, _ => fail .outOfFuel
  | n + 1, e, a => do
    tick
    if atom e then look n e a else do
    let f ← ofOpt (car e)
    let r ← ofOpt (cdr e)
    if atom f then
      if isSym f Sym.quote then ofOpt (car r)
      else if isSym f Sym.cond then evcon n r a
      else if isSym f Sym.atom then do
        let x ← ofOpt (car r); let v ← ev n x a; let v ← logged v
        return ofBool (atom v)
      else if isSym f Sym.car then do
        let x ← ofOpt (car r); let v ← ev n x a; let v ← logged v
        ofOpt (car v)
      else if isSym f Sym.cdr then do
        let x ← ofOpt (car r); let v ← ev n x a; let v ← logged v
        ofOpt (cdr v)
      else if isSym f Sym.cons then do
        let x ← ofOpt (car r); let u ← ev n x a; let u ← logged u
        let r' ← ofOpt (cdr r); let y ← ofOpt (car r'); let v ← ev n y a; let v ← logged v
        return Kernel.cons u v
      else if isSym f Sym.eq then do
        let x ← ofOpt (car r); let u ← ev n x a; let u ← logged u
        let r' ← ofOpt (cdr r); let y ← ofOpt (car r'); let v ← ev n y a; let v ← logged v
        return ofBool (Kernel.eq u v)
      else do
        let g ← look n f a
        ev n (Kernel.cons g r) a
    else do
      let g ← ofOpt (car f)
      let f₁ ← ofOpt (cdr f)
      let p ← ofOpt (car f₁)
      let f₂ ← ofOpt (cdr f₁)
      let body ← ofOpt (car f₂)
      if isSym g Sym.label then
        ev n (Kernel.cons body r) (Kernel.cons (Kernel.cons p f) a)
      else if isSym g Sym.lambda then do
        let b ← bindArgs n p r a a
        ev n body b
      else fail (.syntax e)
/-- cond の枝を、上から順に試す。 -/
def evcon : Nat → V → V → Run V V
  | 0, _, _ => fail .outOfFuel
  | n + 1, r, a => do
    let c ← ofOpt (car r)
    let p ← ofOpt (car c); let v ← ev n p a; let v ← logged v
    if Kernel.eq v nil then do
      let r' ← ofOpt (cdr r)
      evcon n r' a
    else do
      let c' ← ofOpt (cdr c); let x ← ofOpt (car c')
      ev n x a
/-- 引数 `r` を環境 `a` で評価し、仮引数 `ps` と組にして環境 `b` に足す。 -/
def bindArgs : Nat → V → V → V → V → Run V V
  | 0, _, _, _, _ => fail .outOfFuel
  | n + 1, ps, r, a, b =>
    if atom ps then pure b else do
      let k ← ofOpt (car ps)
      let x ← ofOpt (car r); let v ← ev n x a; let v ← logged v
      let ps' ← ofOpt (cdr ps); let r' ← ofOpt (cdr r)
      bindArgs n ps' r' a (Kernel.cons (Kernel.cons k v) b)
end

/-- 空の環境で `e` を評価する。 -/
def run (e : V) (keep : Bool := false) (fuel : Nat := 1000000000) : Except (Err V) (V × Log V) :=
  (ev fuel e nil >>= logged).run { keep }

end

def Err.msg {V : Type} (sh : V → String) : Err V → String
  | .unbound x => s!"値の無い名前です: {sh x}"
  | .syntax e => s!"評価できない式です: {sh e}"
  | .notPair => "アトムの car / cdr は取れません"
  | .outOfFuel => "再帰が深すぎます"

end ImagpartLisp
