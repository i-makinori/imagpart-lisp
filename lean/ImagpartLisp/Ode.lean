import ImagpartLisp.Complex
/-!
# 微分方程式としての計算（RK4）

係数ごとに `x' = 2k (目標 - x)` を解く。周期の前半は `u` が `Phi([w])` を、後半は `w` が `[u]` を追う。
`[.]` は係数を最も近い整数に丸める操作。時刻が周期の整数倍のとき、`[w]` は差分系の状態と一致する。
-/
namespace ImagpartLisp.Ode

/-- 実数係数の多項式。指数は小さい順。 -/
abbrev RPoly := List (Nat × Float)

def ofPoly (h : Poly) : RPoly := h.map fun (e, c) => (e, floatOfInt c)

/-- 係数を丸めて、整数係数に戻す。 -/
def round (h : RPoly) : Poly := h.filterMap fun (e, c) =>
  let r := c.round
  if r == 0 then none else some (e, if r < 0 then -(r.abs.toUInt64.toNat : Int) else (r.toUInt64.toNat : Int))

def at' (h : RPoly) (z : Cx) : Cx :=
  h.foldl (fun s (e, c) => if e < 3000 then s + (z.pow e).scale c else s) 0

/-- `x` と目標を、指数ごとに組にする：(指数, 現在の値, 目標)。 -/
partial def zip : RPoly → RPoly → List (Nat × Float × Float)
  | [], ts => ts.map fun (e, t) => (e, 0, t)
  | xs, [] => xs.map fun (e, x) => (e, x, 0)
  | (e, x) :: xs, (f, t) :: ts =>
    if e == f then (e, x, t) :: zip xs ts
    else if e < f then (e, x, 0) :: zip xs ((f, t) :: ts)
    else (f, 0, t) :: zip ((e, x) :: xs) ts

/-- `x' = 2k (t - x)` を幅 `d` だけ進める。 -/
def rk4 (k d t y : Float) : Float :=
  let f := fun y => 2 * k * (t - y)
  let a := f y
  let b := f (y + d / 2 * a)
  let c := f (y + d / 2 * b)
  let q := f (y + d * c)
  y + d / 6 * (a + 2 * b + 2 * c + q)

/-- 半周期ぶん進める。途中の `z0` での値も返す。 -/
def relax (k : Float) (m : Nat) (x target : RPoly) : RPoly × Array Cx := Id.run do
  let mut s := zip x target
  let mut out := #[]
  for _ in [0:m / 2] do
    s := s.map fun (e, y, t) => (e, rk4 k (1 / m.toFloat) t y, t)
    out := out.push (at' (s.map fun (e, y, _) => (e, y)) z0)
  return (s.map fun (e, y, _) => (e, y), out)

/-- `periods` 周期ぶん解く。`u` の `z0` での値の列と、各周期の終わりの `[w]` を返す。 -/
def solve (Phi : Poly → Poly) (h : Poly) (periods : Nat) (k : Float := 8) (m : Nat := 64) :
    Array Cx × Array Poly := Id.run do
  let mut u := ofPoly h
  let mut w := ofPoly h
  let mut path := #[]
  let mut states := #[round w]
  for _ in [0:periods] do
    let (u', o) := relax k m u (ofPoly (Phi (round w)))
    u := u'
    let (w', _) := relax k m w (ofPoly (round u))
    w := w'
    path := path ++ o ++ Array.replicate (m / 2) (at' u z0)
    states := states.push (round w)
  return (path, states)

end ImagpartLisp.Ode
