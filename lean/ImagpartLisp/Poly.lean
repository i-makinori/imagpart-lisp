/-!
# 函数としてのS式：整数係数の多項式

多項式は「(指数, 係数) の並び」で持つ。指数は小さい順、係数 0 の項は書かない。
Python 版の辞書 `{指数: 係数}` にあたる。次数が 1600 億を超えても、項の数だけのメモリで済む。

  nil = 0,  n番目のアトム = n*z,  cons(f,g)(z) = 1 + z*( f(z^2) + z*g(z^2) )
-/
namespace ImagpartLisp

abbrev Poly := List (Nat × Int)

namespace Poly

/-- 指数 `n` の係数。無ければ 0。 -/
def coeff : Poly → Nat → Int
  | [], _ => 0
  | (e, c) :: h, n => if e = n then c else coeff h n

/-- n 番目のアトム `n*z`。0 番は nil で、空の並び。 -/
def atomN (n : Nat) : Poly := if n = 0 then [] else [(1, (n : Int))]

/-- 作用素 S₁ (`d = 1`) と S₂ (`d = 2`)：`f(z) ↦ z^d * f(z^2)`。 -/
def up (d : Nat) (f : Poly) : Poly := f.map fun t => (2 * t.1 + d, t.2)

/-- `tag + z f(z^2) + z^2 g(z^2)`。S式の対は `tag = 1`、λ抽象は `tag = 2`。 -/
def node (tag : Int) (f g : Poly) : Poly :=
  (0, tag) :: (up 1 f).merge (up 2 g) (fun a b => decide (a.1 ≤ b.1))

def cons (f g : Poly) : Poly := node 1 f g

/-- `h(0) = 0` か。 -/
def atom (h : Poly) : Bool := coeff h 0 == 0

def oddPart : Nat × Int → Option (Nat × Int)
  | (e, c) => if e % 2 = 1 then some (e / 2, c) else none

def evenPart : Nat × Int → Option (Nat × Int)
  | (e, c) => if e % 2 = 0 ∧ e ≠ 0 then some (e / 2 - 1, c) else none

/-- `k(z) = (h(z) - h(0)) / z` の偶部（S₁ の随伴）。 -/
def car (h : Poly) : Poly := h.filterMap oddPart

/-- `k(z)` の奇部（S₂ の随伴）。 -/
def cdr (h : Poly) : Poly := h.filterMap evenPart

/-- アトムとして `f - g = 0` か。 -/
def eq (f g : Poly) : Bool := atom f && atom g && f == g

/-- 次数。0 の次数は -1 と決める。 -/
def deg (h : Poly) : Int := h.foldr (fun t d => max (t.1 : Int) d) (-1)

end Poly
end ImagpartLisp
