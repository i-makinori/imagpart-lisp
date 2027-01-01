import ImagpartLisp.Kernel
/-! # 倍精度の複素数と、多項式の値（数値計算用。証明には使わない） -/
namespace ImagpartLisp

structure Cx where
  re : Float
  im : Float
  deriving Inhabited

namespace Cx
instance : Add Cx := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub Cx := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul Cx := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Neg Cx := ⟨fun a => ⟨-a.re, -a.im⟩⟩
def ofFloat (x : Float) : Cx := ⟨x, 0⟩
instance : OfNat Cx n := ⟨⟨n.toFloat, 0⟩⟩
def scale (k : Float) (a : Cx) : Cx := ⟨k * a.re, k * a.im⟩
def normSq (a : Cx) : Float := a.re * a.re + a.im * a.im
def abs (a : Cx) : Float := a.normSq.sqrt
def arg (a : Cx) : Float := Float.atan2 a.im a.re
/-- 割り算。`b` が巨大でも桁あふれしないよう、大きい方の成分で割ってから計算する。 -/
def div (a b : Cx) : Cx :=
  let k := max b.re.abs b.im.abs
  let x := b.re / k
  let y := b.im / k
  let d := k * (x * x + y * y)
  ⟨(a.re * x + a.im * y) / d, (a.im * x - a.re * y) / d⟩
instance : Div Cx := ⟨div⟩
def polar (r t : Float) : Cx := ⟨r * t.cos, r * t.sin⟩

/-- 2進法によるべき乗。 -/
partial def powAux (acc z : Cx) (n : Nat) : Cx :=
  if n == 0 then acc
  else powAux (if n % 2 == 1 then acc * z else acc) (z * z) (n / 2)
def pow (z : Cx) (n : Nat) : Cx := powAux 1 z n

def «show» (z : Cx) : String :=
  s!"{z.re} {if z.im < 0 then "-" else "+"} {z.im.abs}i"
end Cx

def pi : Float := 3.14159265358979323846

/-- 図と検算に使う点。`|z0| < 1` なので、高い次数の項は無視できる。 -/
def z0 : Cx := Cx.polar 0.72 1.1

def floatOfInt (c : Int) : Float := Float.ofInt c

/-- 多項式の値。3000 次以上の項は `|z| < 1` で無視する。指数は小さい順に並んでいる。 -/
def Poly.at (h : Poly) (z : Cx) : Cx := go h 0 1 0
where
  go : Poly → Nat → Cx → Cx → Cx
    | [], _, _, s => s
    | (e, c) :: h, e₀, w, s =>
      if e ≥ 3000 then s else
      let w := w * z.pow (e - e₀)
      go h e w (s + w.scale (floatOfInt c))

/-- 同じ函数を、定義式 `1 + z (f(z²) + z g(z²))` の再帰で評価する。 -/
def Tree.at : Tree → Cx → Cx
  | .atom n, z => z.scale n.toFloat
  | .cons f g, z =>
    if z.abs < 1e-18 then 1 else
    let w := z * z
    1 + z * f.at w + w * g.at w

/-! ## 乱数（SplitMix64。再現できるように自前で持つ） -/
structure Rng where
  s : UInt64

namespace Rng
def next (r : Rng) : UInt64 × Rng :=
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)
/-- `0 … n-1` -/
def nat (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  ((x >>> 11).toNat % n, r)
/-- `[0, 1)` -/
def unit (r : Rng) : Float × Rng :=
  let (x, r) := r.next
  ((x >>> 11).toNat.toFloat / 9007199254740992.0, r)
end Rng

/-- 表示用：小数点以下 `d` 桁。 -/
def fmt (x : Float) (d : Nat := 1) : String :=
  if x.isNaN || x.isInf then toString x else
  let k := (x.abs * (10.0 ^ d.toFloat)).round.toUInt64.toNat
  let sign := if x < 0 && k != 0 then "-" else ""
  if d == 0 then s!"{sign}{k}" else
  let frac := toString (k % 10 ^ d)
  s!"{sign}{k / 10 ^ d}." ++ String.ofList (List.replicate (d - frac.length) '0') ++ frac

/-- 表示用：誤差などの小さい数を `1.2e-16` の形で書く。 -/
def sci (x : Float) : String :=
  if x == 0 || x.isNaN || x.isInf then toString x else
  let e := x.abs.log10.floor
  let (m, e) := if x.abs / 10.0 ^ e ≥ 9.95 then (x / 10.0 ^ (e + 1), e + 1) else (x / 10.0 ^ e, e)
  s!"{fmt m}e{if e < 0 then "-" else "+"}{fmt e.abs 0}"

end ImagpartLisp
