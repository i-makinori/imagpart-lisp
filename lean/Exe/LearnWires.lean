import ImagpartLisp
/-!
ボタンを押す前後の絵だけから、1歩の規則（どのセルがどこを見ているか）を当てる。

セルごとに「押す前の値の列」と「押した後の値の列」をビット列にまとめる。
後の列が、あるセルの前の列とちょうど同じなら、そのセルを見ている候補になる。
-/
open ImagpartLisp

def n : Nat := 32

/-- 行き先の候補が1つだけ残り、それが正しかったセルの割合。`n*n` 番は「画面の外（いつも 0）」。 -/
def test (src : Array (Option Nat)) (before : Array (Array Bool)) : Float := Id.run do
  let after := before.map (Wiring.step src)
  let history : Array (Array Bool) → Nat → UInt64 := fun A p =>
    A.foldl (fun h s => (h <<< 1) ||| (if s[p]! then 1 else 0)) 0
  -- 前の列 → (その列を持つセルの数, その1つ)
  let mut count : Std.HashMap UInt64 (Nat × Nat) := {}
  count := count.insert 0 (1, n * n)
  for p in [0:n * n] do
    let h := history before p
    let (k, _) := count.getD h (0, 0)
    count := count.insert h (k + 1, p)
  let mut ok := 0
  for p in [0:n * n] do
    if count[history after p]? == some (1, src[p]!.getD (n * n)) then ok := ok + 1
  return ok.toFloat / (n * n).toFloat

def main : IO Unit := do
  let src := Wiring.sources n ⟨-0.122, 0.745⟩
  let mut s := Array.replicate (n * n) true
  let mut log := #[]
  for _ in [0:20] do
    log := log.push s
    s := Wiring.step src s
  IO.println s!"全点灯から20回押した記録: 規則が確定したセル {fmt (100 * test src log)}%"
  let mut r : Rng := ⟨0⟩
  for m in [5, 10, 15, 20, 25, 30] do
    let mut total := 0.0
    for _ in [0:5] do
      let mut pics := #[]
      for _ in [0:m] do
        let mut pic := #[]
        for _ in [0:n * n] do
          let (b, r') := r.nat 2
          r := r'
          pic := pic.push (b == 1)
        pics := pics.push pic
      total := total + test src pics
    IO.println s!"でたらめな絵 {m}枚で1回ずつ: {fmt (20 * total)}%"
