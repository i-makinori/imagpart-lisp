import ImagpartLisp.Complex
import ImagpartLisp.Png
/-!
# 図：文字と線は SVG、塗りつぶした画像は PNG を SVG に埋め込む

出来た `.svg` は、ブラウザでそのまま開ける。
-/
namespace ImagpartLisp

abbrev RGB := UInt8 × UInt8 × UInt8

def toByte (x : Float) : UInt8 := ((max 0 (min 1 x)) * 255).round.toUInt8

/-- 色相・彩度・明度（すべて 0…1）から色へ。 -/
def hsv (h s v : Float) : RGB :=
  let h6 := (h - h.floor) * 6
  let i := h6.floor
  let f := h6 - i
  let p := v * (1 - s)
  let q := v * (1 - s * f)
  let t := v * (1 - s * (1 - f))
  let (r, g, b) := match i.toUInt64.toNat % 6 with
    | 0 => (v, t, p) | 1 => (q, v, p) | 2 => (p, v, t)
    | 3 => (p, q, v) | 4 => (t, p, v) | _ => (v, p, q)
  (toByte r, toByte g, toByte b)

/-- matplotlib の viridis と magma（CC0）を 17 点で写したもの。間は直線で補う。 -/
def viridis : Array RGB := #[(68,1,84),(72,24,106),(71,45,123),(66,64,134),(59,82,139),(51,99,141),
  (44,114,142),(38,130,142),(33,145,140),(31,160,136),(40,174,128),(63,188,115),(94,201,98),
  (132,212,75),(173,220,48),(216,226,25),(253,231,37)]
def magma : Array RGB := #[(0,0,4),(10,8,34),(29,17,71),(54,16,107),(81,18,124),(106,28,129),
  (131,38,129),(156,46,127),(183,55,121),(208,65,111),(231,82,99),(245,107,92),(252,137,97),
  (254,167,114),(254,196,136),(253,226,163),(252,253,191)]

def cmap (m : Array RGB) (x : Float) : RGB :=
  let x := (max 0 (min 1 x)) * 16
  let i := min 15 x.floor.toUInt64.toNat
  let f := x - i.toFloat
  let (r, g, b) := m[i]!
  let (r', g', b') := m[i + 1]!
  let mix (a b : UInt8) : UInt8 := (a.toNat.toFloat * (1 - f) + b.toNat.toFloat * f).round.toUInt8
  (mix r r', mix g g', mix b b')

def hex2 (x : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!]
def RGB.css : RGB → String | (r, g, b) => s!"#{hex2 r}{hex2 g}{hex2 b}"

/-- 0 … n-1 を並列に計算する。 -/
def parMap {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  ((Array.range n).map fun i => Task.spawn fun _ => f i).map Task.get

/-- 画素ごとに色を決めて画像を作る。`f x y` の `y` は下から上へ数える。 -/
def render (w h : Nat) (f : Nat → Nat → RGB) : Image :=
  let band := 16
  let parts := parMap ((h + band - 1) / band) fun k => Id.run do
    let mut out := ByteArray.emptyWithCapacity (band * w * 3)
    for r in [k * band : min h ((k + 1) * band)] do
      for x in [0:w] do
        let (r, g, b) := f x (h - 1 - r)
        out := ((out.push r).push g).push b
    return out
  { w, h, data := parts.foldl (· ++ ·) ByteArray.empty }

/-- `[lo, hi]` を `n` 点で等分した `i` 番目（両端を含む）。 -/
def linspace (lo hi : Float) (n i : Nat) : Float :=
  lo + (hi - lo) * i.toFloat / (n - 1).toFloat

/-- 単位円板の上で、値の偏角を色相、絶対値を濃淡で描く。 -/
def phase (h : Poly) (n : Nat) : Image :=
  let h : Poly := h.takeWhile (·.1 < 3000)
  render n n fun i j =>
    let z : Cx := ⟨linspace (-1) 1 n i, linspace (-1) 1 n j⟩
    if z.abs < 0.995 then
      let w := h.at z
      let l := (w.abs + 1e-12).log2
      hsv (w.arg / (2 * pi)) 0.75 (0.55 + 0.45 * (l - l.floor))
    else (11, 13, 18)

/-! ## SVG -/

structure Range where
  x₀ : Float
  x₁ : Float
  y₀ : Float
  y₁ : Float

/-- 図の中の1枚。`px, py` は左上、`pw, ph` は大きさ（画素）。 -/
structure Panel where
  px : Float
  py : Float
  pw : Float
  ph : Float
  r : Range
  title : String := ""
  /-- 目盛りを描くか。 -/
  ticks : Bool := true
  bg : String := "#000"
  titleSize : Nat := 16

namespace Panel
def sx (p : Panel) (x : Float) : Float := p.px + (x - p.r.x₀) / (p.r.x₁ - p.r.x₀) * p.pw
def sy (p : Panel) (y : Float) : Float := p.py + p.ph - (y - p.r.y₀) / (p.r.y₁ - p.r.y₀) * p.ph

def esc (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

def text (x y : Float) (s : String) (size : Nat := 13) (fill : String := "#fff")
    (anchor : String := "start") (extra : String := "") : String :=
  s!"<text x='{fmt x}' y='{fmt y}' font-size='{size}' fill='{fill}' text-anchor='{anchor}' {extra}>{esc s}</text>\n"

/-- きりのよい目盛りの間隔。 -/
def step (span : Float) : Float :=
  let raw := span / 6
  let m := 10.0 ^ raw.log10.floor
  let q := raw / m
  if q ≤ 1 then m else if q ≤ 2 then 2 * m else if q ≤ 5 then 5 * m else 10 * m

def tickList (lo hi : Float) : List (Float × String) :=
  let d := step (hi - lo)
  let digits := if d ≥ 1 then 0 else if d ≥ 0.1 then 1 else 2
  let k₀ := (lo / d - 1e-9).ceil
  let n := ((hi / d + 1e-9).floor - k₀).toUInt64.toNat
  (List.range (n + 1)).map fun i => let x := (k₀ + i.toFloat) * d; (x, fmt x digits)

/-- 枠・題・目盛り。中身より先に置く。 -/
def frame (p : Panel) : String := Id.run do
  let mut s := s!"<rect x='{fmt p.px}' y='{fmt p.py}' width='{fmt p.pw}' height='{fmt p.ph}' fill='{p.bg}' stroke='#2a2f3a'/>\n"
  s := s ++ text (p.px + p.pw / 2) (p.py - 12) p.title p.titleSize "#fff" "middle"
  if p.ticks then
    for (x, l) in tickList p.r.x₀ p.r.x₁ do
      s := s ++ text (p.sx x) (p.py + p.ph + 16) l 11 "#999" "middle"
    for (y, l) in tickList p.r.y₀ p.r.y₁ do
      s := s ++ text (p.px - 6) (p.sy y + 4) l 11 "#999" "end"
  return s

/-- 枠いっぱいに画像を貼る。 -/
def image (p : Panel) (im : Image) (pixelated : Bool := false) : String :=
  s!"<image x='{fmt p.px}' y='{fmt p.py}' width='{fmt p.pw}' height='{fmt p.ph}' preserveAspectRatio='none' {if pixelated then "style='image-rendering:pixelated'" else ""} href='data:image/png;base64,{Png.base64 (Png.encode im)}'/>\n"

def dot (p : Panel) (z : Cx) (rad : Float) (fill : String) (extra : String := "") : String :=
  s!"<circle cx='{fmt (p.sx z.re) 2}' cy='{fmt (p.sy z.im) 2}' r='{fmt rad}' fill='{fill}' {extra}/>\n"

def line (p : Panel) (zs : Array Cx) (stroke : String) (width : Float) (extra : String := "") : String :=
  let pts := " ".intercalate (zs.toList.map fun z => s!"{fmt (p.sx z.re) 2},{fmt (p.sy z.im) 2}")
  s!"<polyline points='{pts}' fill='none' stroke='{stroke}' stroke-width='{fmt width 2}' {extra}/>\n"

def star (p : Panel) (z : Cx) (rad : Float) (fill : String) : String :=
  let pts := (List.range 10).map fun i =>
    let a := pi / 2 + i.toFloat * pi / 5
    let r := if i % 2 == 0 then rad else rad * 0.4
    s!"{fmt (p.sx z.re + r * a.cos) 2},{fmt (p.sy z.im - r * a.sin) 2}"
  s!"<polygon points='{" ".intercalate pts}' fill='{fill}' stroke='#fff' stroke-width='1'/>\n"

def label (p : Panel) (z : Cx) (dx dy : Float) (s : String) (anchor : String := "start") : String :=
  text (p.sx z.re + dx) (p.sy z.im + dy) s 14 "#fff" anchor

/-- 右脇の色見本。 -/
def colorbar (p : Panel) (m : Array RGB) (top : Nat) (name : String) : String := Id.run do
  let x := p.px + p.pw + 14
  let mut s := ""
  for i in [0:64] do
    s := s ++ s!"<rect x='{fmt x}' y='{fmt (p.py + p.ph * (63 - i.toFloat) / 64)}' width='14' height='{fmt (p.ph / 64 + 0.6)}' fill='{(cmap m (i.toFloat / 63)).css}'/>\n"
  for i in [0:5] do
    s := s ++ text (x + 19) (p.py + p.ph * (1 - i.toFloat / 4) + 4) (toString (top * i / 4)) 11 "#999"
  let (cx, cy) := (x + 62, p.py + p.ph / 2)
  return s ++ text cx cy name 12 "#ccc" "middle" s!"transform='rotate(-90 {fmt cx} {fmt cy})'"

/-- 凡例。`x, y` は枠の左上からの位置。 -/
def legend (p : Panel) (x y w : Float) (items : List (String × String)) : String := Id.run do
  let (x, y) := (p.px + x, p.py + y)
  let mut s := s!"<rect x='{fmt x}' y='{fmt y}' width='{fmt w}' height='{fmt (items.length.toFloat * 20 + 10)}' rx='4' fill='#111' stroke='#555'/>\n"
  let mut k := 0.0
  for (c, t) in items do
    s := s ++ s!"<circle cx='{fmt (x + 14)}' cy='{fmt (y + 15 + 20 * k)}' r='4' fill='{c}'/>\n" ++
      text (x + 26) (y + 20 + 20 * k) t 13
    k := k + 1
  return s

end Panel

def svg (w h : Nat) (body : String) : String :=
  s!"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 {w} {h}' width='{w}' height='{h}' font-family=\"'Noto Sans CJK JP','Noto Sans JP','Yu Gothic','Hiragino Sans','Meiryo',sans-serif\">\n<rect width='{w}' height='{h}' fill='#0b0d12'/>\n{body}</svg>\n"

def saveSvg (name : String) (w h : Nat) (body : String) : IO Unit := do
  IO.FS.writeFile name (svg w h body)
  IO.println s!"図を書き出しました: {name}"

/-- `zs` がちょうど入る範囲に、余白を足したもの。 -/
def fit (zs : Array Cx) (margin : Float := 0.06) : Range := Id.run do
  let mut r : Range := ⟨1e300, -1e300, 1e300, -1e300⟩
  for z in zs do
    r := ⟨min r.x₀ z.re, max r.x₁ z.re, min r.y₀ z.im, max r.y₁ z.im⟩
  let dx := (r.x₁ - r.x₀) * margin
  let dy := (r.y₁ - r.y₀) * margin
  return ⟨r.x₀ - dx, r.x₁ + dx, r.y₀ - dy, r.y₁ + dy⟩

/-- 縦横の縮尺を等しくする（正方形の枠用）。 -/
def Range.square (r : Range) : Range :=
  let s := max (r.x₁ - r.x₀) (r.y₁ - r.y₀) / 2
  let cx := (r.x₀ + r.x₁) / 2
  let cy := (r.y₀ + r.y₁) / 2
  ⟨cx - s, cx + s, cy - s, cy + s⟩

/-! ## 2次元ヒストグラム -/

/-- `n × n` の度数。行は虚部、列は実部。 -/
structure Hist where
  n : Nat
  r : Range
  c : FloatArray

namespace Hist
def empty (n : Nat) (r : Range) : Hist := ⟨n, r, ⟨Array.replicate (n * n) 0⟩⟩
@[inline] def add (h : Hist) (x y : Float) : Hist :=
  let ⟨n, r, c⟩ := h
  let i := (x - r.x₀) / (r.x₁ - r.x₀) * n.toFloat
  let j := (y - r.y₀) / (r.y₁ - r.y₀) * n.toFloat
  if 0 ≤ i && i < n.toFloat && 0 ≤ j && j < n.toFloat then
    let k := j.toUInt64.toNat * n + i.toUInt64.toNat
    ⟨n, r, c.set! k (c.get! k + 1)⟩
  else ⟨n, r, c⟩
def merge (a b : Hist) : Hist := Id.run do
  let mut c := a.c
  for i in [0:a.n * a.n] do c := c.set! i (c.get! i + b.c.get! i)
  return { a with c }
def image (h : Hist) : Image :=
  let top := h.c.foldl max 0
  render h.n h.n fun x y => cmap magma ((1 + h.c.get! (y * h.n + x)).log / (1 + top).log)
end Hist

end ImagpartLisp
