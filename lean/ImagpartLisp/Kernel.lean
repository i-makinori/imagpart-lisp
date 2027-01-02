import ImagpartLisp.Poly
/-!
# Lisp の土台になる演算

評価器は `Kernel` の中身を知らない。実体は2つある。
* `Poly`：正則函数としてのS式
* `Tree`：照合用の、普通の対のデータ構造（Python 版の `Pair`）
-/
namespace ImagpartLisp

class Kernel (V : Type) where
  atomN : Nat → V
  cons : V → V → V
  atom : V → Bool
  /-- 取り出せないときは `none`。 -/
  car : V → Option V
  cdr : V → Option V
  eq : V → V → Bool

/-- 普通の Lisp の値。`atom 0` が nil。 -/
inductive Tree where
  | atom (n : Nat)
  | cons (a b : Tree)
  deriving DecidableEq, Inhabited, Repr

namespace Tree

abbrev nil : Tree := .atom 0

def isAtom : Tree → Bool
  | atom _ => true
  | cons _ _ => false

def eq : Tree → Tree → Bool
  | atom m, atom n => m == n
  | _, _ => false

def car? : Tree → Option Tree
  | atom _ => none
  | cons a _ => some a

def cdr? : Tree → Option Tree
  | atom _ => none
  | cons _ b => some b

end Tree

instance : Kernel Tree where
  atomN := .atom
  cons := .cons
  atom := Tree.isAtom
  car := Tree.car?
  cdr := Tree.cdr?
  eq := Tree.eq

/-- Python 版と同じく、`car` / `cdr` はアトムにも適用でき、失敗しない。 -/
instance : Kernel Poly where
  atomN := Poly.atomN
  cons := Poly.cons
  atom := Poly.atom
  car h := some (Poly.car h)
  cdr h := some (Poly.cdr h)
  eq := Poly.eq

/-- 木を多項式に写す。S式の集合 S は、この写像の像である。 -/
def Tree.toPoly : Tree → Poly
  | .atom n => Poly.atomN n
  | .cons a b => Poly.cons a.toPoly b.toPoly

/-! ## 予約された名前の番号（`Names.init` と同じ順） -/
namespace Sym
abbrev t := 1
abbrev quote := 2
abbrev atom := 3
abbrev eq := 4
abbrev car := 5
abbrev cdr := 6
abbrev cons := 7
abbrev cond := 8
abbrev lambda := 9
abbrev label := 10
end Sym

end ImagpartLisp
