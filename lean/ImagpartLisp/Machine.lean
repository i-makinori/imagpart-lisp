import ImagpartLisp.Eval
/-!
# 1歩ずつ進む機械：差分系 h(t+dt) = Phi(h(t))

状態も1つのS式、つまり1つの函数である。
* `(E e a . k)`：式 `e` を環境 `a` で評価中。続きは `k`
* `(V v . k)`：値 `v` を続き `k` に渡すところ

`k` がアトムになった `(V v . k)` が停止で、`Phi` の不動点になる。
-/
namespace ImagpartLisp
open Kernel

/-- 機械の札に使う名前。`Names.init` の直後に、この順で足す。 -/
def Names.machine : Names := Names.init ++ #["E", "V", "kcond", "k1", "k2a", "k2b", "karg"]

namespace Sym
abbrev E := 11
abbrev V := 12
abbrev kcond := 13
abbrev k1 := 14
abbrev k2a := 15
abbrev k2b := 16
abbrev karg := 17
end Sym

namespace Machine
variable {V : Type} [Kernel V]

/-- 名前の番号 → アトム。 -/
abbrev S (n : Nat) : V := atomN n
local infixr:67 " ∷ " => Kernel.cons

def look : Nat → V → V → Option V
  | 0, _, _ => none
  | n + 1, x, a => do
    let p ← car a
    let k ← car p
    if Kernel.eq k x then cdr p else
      let a' ← cdr a
      look n x a'

def start (e : V) : V := S Sym.E ∷ e ∷ S 0 ∷ S 0

/-- 式 `e` を見て1歩進む。 -/
def stepE (fuel : Nat) (e a k : V) : Option V := do
  let goE (e a k : V) : V := S Sym.E ∷ e ∷ a ∷ k
  if atom e then
    let v ← look fuel e a
    return S Sym.V ∷ v ∷ k
  else
  let f ← car e
  let r ← cdr e
  if atom f then
    if isSym f Sym.quote then
      let x ← car r
      return S Sym.V ∷ x ∷ k
    else if isSym f Sym.cond then
      let c ← car r; let p ← car c
      return goE p a ((S Sym.kcond ∷ r ∷ a) ∷ k)
    else if isSym f Sym.atom || isSym f Sym.car || isSym f Sym.cdr then
      let x ← car r
      return goE x a ((S Sym.k1 ∷ f) ∷ k)
    else if isSym f Sym.cons || isSym f Sym.eq then
      let x ← car r; let r' ← cdr r; let y ← car r'
      return goE x a ((S Sym.k2a ∷ f ∷ y ∷ a) ∷ k)
    else
      let g ← look fuel f a
      return goE (g ∷ r) a k
  else
  let g ← car f
  let f₁ ← cdr f
  let p ← car f₁
  let f₂ ← cdr f₁
  let body ← car f₂
  if isSym g Sym.label then return goE (body ∷ r) ((p ∷ f) ∷ a) k
  else if atom p then return goE body a k
  else
    let x ← car r; let r' ← cdr r
    return goE x a ((S Sym.karg ∷ p ∷ r' ∷ a ∷ body ∷ a) ∷ k)

/-- 値 `v` を、続きの先頭の枠 `(t . q)` に渡して1歩進む。 -/
def stepV (v t q k : V) : Option V := do
  let goE (e a k : V) : V := S Sym.E ∷ e ∷ a ∷ k
  let goV (v k : V) : V := S Sym.V ∷ v ∷ k
  if isSym t Sym.kcond then
    let r ← car q; let a ← cdr q
    if Kernel.eq v nil then
      let r' ← cdr r; let c ← car r'; let p ← car c
      return goE p a ((S Sym.kcond ∷ r' ∷ a) ∷ k)
    else
      let c ← car r; let c' ← cdr c; let x ← car c'
      return goE x a k
  else if isSym t Sym.k1 then
    if isSym q Sym.atom then return goV (ofBool (atom v)) k
    else if isSym q Sym.car then
      let x ← car v
      return goV x k
    else
      let x ← cdr v
      return goV x k
  else if isSym t Sym.k2a then
    let f ← car q; let q' ← cdr q; let y ← car q'; let a ← cdr q'
    return goE y a ((S Sym.k2b ∷ f ∷ v) ∷ k)
  else if isSym t Sym.k2b then
    let f ← car q; let u ← cdr q
    if isSym f Sym.cons then return goV (u ∷ v) k
    else return goV (ofBool (Kernel.eq u v)) k
  else
    let ps ← car q; let q₁ ← cdr q
    let r ← car q₁; let q₂ ← cdr q₁
    let a ← car q₂; let q₃ ← cdr q₂
    let body ← car q₃; let new ← cdr q₃
    let p ← car ps; let ps' ← cdr ps
    let new' := (p ∷ v) ∷ new
    if atom ps' then return goE body new' k
    else
      let x ← car r; let r' ← cdr r
      return goE x a ((S Sym.karg ∷ ps' ∷ r' ∷ a ∷ body ∷ new') ∷ k)

/-- 1歩の計算。停止した状態は動かさない。正しい状態でなければ `none`。 -/
def Phi (h : V) (fuel : Nat := 1000000) : Option V := do
  let m ← car h
  let h₁ ← cdr h
  let x ← car h₁
  let h₂ ← cdr h₁
  if isSym m Sym.E then
    let a ← car h₂
    let k ← cdr h₂
    stepE fuel x a k
  else if atom h₂ then return h
  else
    let fr ← car h₂
    let k ← cdr h₂
    let t ← car fr
    let q ← cdr fr
    stepV x t q k

/-- 不動点に着くまでの状態の列。 -/
partial def orbit [BEq V] (e : V) : Option (Array V) := go (start e) #[]
where
  go (h : V) (acc : Array V) : Option (Array V) := do
    let g ← Phi h
    let acc := acc.push h
    if g == h then return acc else go g acc

end Machine
end ImagpartLisp
