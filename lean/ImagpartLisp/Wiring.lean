import ImagpartLisp.Complex
/-! # 配線だけの回路：格子のセル z が、セル z²+c を見る -/
namespace ImagpartLisp.Wiring

/-- 画面の半分の幅。 -/
def R : Float := 1.6

/-- `i` 番目のセルの中心の座標。 -/
def coord (n : Nat) (R : Float) (i : Nat) : Float :=
  (i.toFloat + 0.5) / n.toFloat * 2 * R - R

/-- セルごとの、見ている先のセルの番号（`行 * n + 列`）。画面の外なら `none`。 -/
def sources (n : Nat) (c : Cx) : Array (Option Nat) :=
  (Array.range (n * n)).map fun p =>
    let z : Cx := ⟨coord n R (p % n), coord n R (p / n)⟩
    let w := z * z + c
    let i := ((w.re + R) / (2 * R) * n.toFloat).floor
    let j := ((w.im + R) / (2 * R) * n.toFloat).floor
    if 0 ≤ i && i < n.toFloat && 0 ≤ j && j < n.toFloat then
      some (j.toUInt64.toNat * n + i.toUInt64.toNat)
    else none

/-- 1拍。すべてのセルが、同時に見ている先の値になる。 -/
def step (src : Array (Option Nat)) (s : Array Bool) : Array Bool :=
  src.map fun
    | some k => s[k]!
    | none => false

end ImagpartLisp.Wiring
