import Std.Data.HashSet
import ImagpartLisp.SelfEval
import ImagpartLisp.Lambda
import ImagpartLisp.Plot
/-!
# web 画面に返す答えを作る

評価も簡約も、**多項式の上で**行う。使うのは、証明で扱ったものと同じ `ev` と `Lam.beta` である。
結果は JSON の文字列にする。通信は `Exe/LabServer.lean` が受け持つ。
-/
namespace ImagpartLisp.Web

/-! ## JSON と表示 -/

def jstr (s : String) : String := Id.run do
  let mut o := "\""
  for c in s.toList do
    o := o ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
      | c => if c.toNat < 32 then " " else c.toString
  return o.push '"'

def jnum (x : Float) : String := if x.isNaN || x.isInf then "null" else toString x
def jcx (z : Cx) : String := s!"[{jnum z.re},{jnum z.im}]"
def jobj (l : List (String × String)) : String :=
  "{" ++ ",".intercalate (l.map fun (k, v) => jstr k ++ ":" ++ v) ++ "}"
def jarr (l : List String) : String := "[" ++ ",".intercalate l ++ "]"
def jerr (m : String) : String := jobj [("error", jstr m)]

def sup (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c => "⁰¹²³⁴⁵⁶⁷⁸⁹".toList.getD (c.toNat - 48) c)

/-- 多項式を、低い次数から `k` 項まで書く。 -/
def polyText (h : Poly) (k : Nat) : String :=
  let term : Nat × Int → String := fun (e, c) =>
    if e == 0 then toString c
    else (if c == 1 then "" else toString c) ++ "z" ++ (if e == 1 then "" else sup e)
  if h.isEmpty then "0"
  else " + ".intercalate ((h.take k).map term) ++ (if h.length > k then " + …" else "")

def clip (s : String) (n : Nat) : String :=
  if s.length > n then String.ofList (s.toList.take n) ++ " …" else s

/-! ## Lisp -/

/-- 表示や図を省く大きさ。 -/
def tooBig : Nat := 20000

/-- `src` を評価する。`self` なら、Lisp で書いた eval に評価させる。 -/
def lisp (self : Bool) (src : String) : String :=
  match parse src with
  | .error m => jerr m
  | .ok p =>
    let (_, ns) := (build (V := Poly) p).run Names.init
    let (e, ns) := (build (V := Poly) (if self then onLisp p else p)).run ns
    match run e true with
    | .error m => jerr (clip (m.msg (Poly.show ns)) 200)
    | .ok (v, log) =>
      let (_, pts) := log.trace.foldr (init := (({} : Std.HashSet Poly), (#[] : Array Cx)))
        fun h (seen, pts) => if seen.contains h then (seen, pts) else (seen.insert h, pts.push (h.at z0))
      let answer :=
        if v.length > tooBig then s!"大きすぎるので表示を省きます（{v.length} 項）"
        else match v.toTree? with
          | some t => t.show ns
          | none => "S式ではない多項式です（アトムの car / cdr を取った可能性があります）"
      jobj [("answer", jstr answer), ("steps", toString log.steps),
        ("terms", jarr [toString e.length, toString v.length]), ("degree", jstr (toString e.deg)),
        ("poly", jstr (polyText v 14)), ("value", jcx (v.at z0)), ("z0", jcx z0),
        ("points", jarr ((pts.push (v.at z0)).toList.map jcx)),
        ("phase", jstr ("data:image/png;base64," ++ Png.base64 (Png.encode (phase v 260))))]

/-! ## λ項 -/
namespace Lambda
open Lam Poly

def lex (src : String) : List String :=
  let flush (cur : List Char) (out : List String) : List String :=
    if cur.isEmpty then out else String.ofList cur.reverse :: out
  let (cur, out) := src.toList.foldl (init := (([] : List Char), ([] : List String)))
    fun (cur, out) c =>
      let c := if c == '\\' then 'λ' else c
      if c == 'λ' || c == '.' || c == '(' || c == ')' then ([], c.toString :: flush cur out)
      else if c.isWhitespace || c == '　' then ([], flush cur out)
      else (c :: cur, out)
  (flush cur out).reverse

/-- 自由変数の名前を、初めて現れた順に覚える。 -/
abbrev P := StateT (Array String) (Except String)

mutual
/-- 適用の並び。`)` か終わりまで読む。`env` は束縛中の変数（内側が先頭）。 -/
partial def term (env : List String) (acc : Option Poly) : List String → P (Poly × List String)
  | [] => done acc []
  | ")" :: ts => done acc (")" :: ts)
  | ts => do
    let (a, ts) ← atom env ts
    term env (some (match acc with | some f => app f a | none => a)) ts
partial def atom (env : List String) : List String → P (Poly × List String)
  | "λ" :: ts => do
    let vs := ts.takeWhile (fun t => !["λ", ".", "(", ")"].contains t)
    match ts.drop vs.length, vs with
    | "." :: ts, _ :: _ =>
      let (b, ts) ← term (vs.reverse ++ env) none ts
      return (vs.foldl (fun b _ => lam b) b, ts)
    | _, _ => throw "λ の後は「変数.」の形で書いてください"
  | "(" :: ts => do
    match ← term env none ts with
    | (a, ")" :: ts) => return (a, ts)
    | _ => throw "括弧が閉じていません"
  | "." :: _ => throw "余分な「.」があります"
  | x :: ts => do
    if let some i := env.idxOf? x then return (var i, ts)
    let free ← get
    match free.idxOf? x with
    | some i => return (var (env.length + i), ts)
    | none => set (free.push x); return (var (env.length + free.size), ts)
  | [] => throw "項が途中で終わっています"
partial def done : Option Poly → List String → P (Poly × List String)
  | some a, ts => return (a, ts)
  | none, _ => throw "項が空です"
end

def parse (src : String) : Except String (Poly × Array String) := do
  match ← (term [] none (lex src)).run #[] with
  | ((h, []), free) => return (h, free)
  | _ => throw "閉じ括弧が多すぎます"

/-- 束縛の深さ `d` の変数に付ける名前。自由変数と重ならないものを選ぶ。 -/
def boundName (free : Array String) (d : Nat) : String :=
  let p := ["x", "y", "z", "u", "v", "w", "p", "q", "r", "s"].filter (!free.contains ·)
  if p.isEmpty then s!"b{d}'" else
  p[d % p.length]! ++ (if d ≥ p.length then toString (d / p.length) else "")

/-- `w` は括弧の要り方：0 = 不要、1 = 函数の位置、2 = 引数の位置。 -/
partial def text (free : Array String) (h : Poly) (d w : Nat := 0) : String :=
  let par (b : Bool) (s : String) := if b then s!"({s})" else s
  if tag h == 0 then
    let i := idx h
    if i < d then boundName free (d - 1 - i) else free.getD (i - d) "?"
  else if tag h == 1 then
    par (w == 2) (text free (car h) d 1 ++ " " ++ text free (cdr h) d 2)
  else par (w != 0) s!"λ{boundName free d}.{text free (car h) (d + 1)}"

/-- まだ簡約できる場所があるか。 -/
partial def reducible (h : Poly) : Bool :=
  if tag h == 0 then false
  else if tag h == 2 then reducible (car h)
  else tag (car h) == 2 || reducible (car h) || reducible (cdr h)

/-- 最初の項から `steps` 歩まで進める。 -/
def run (steps : Nat) (src : String) : String := Id.run do
  let (h₀, free) ← match parse src with
    | .ok r => pure r
    | .error m => return jerr m
  let mut h := h₀
  let mut seen := #[h]
  let mut stop := ""
  for _ in [0:steps] do
    if !reducible h then stop := "これ以上簡約できません。計算が終わりました。"; break
    let g := beta h
    if g.length > tooBig then stop := "項が大きくなりすぎたので止めました。"; break
    h := g
    let back := (seen.reverse.idxOf? g).map (· + 1)
    seen := seen.push g
    if let some p := back then
      stop := if p == 1 then "1歩進んでも同じ項です。止まっていないのに、動きません。"
        else s!"{p} 歩ごとに同じ項に戻ります。振動しています。"
      break
  let pts := seen.map (·.at z0)
  let move := if pts.size < 2 then none else some (pts[pts.size - 1]! - pts[pts.size - 2]!).abs
  if stop == "" && move.any (· < 1e-9) then
    stop := "項は変わり続けていますが、値はほぼ動きません。収束しているようです。"
  return jobj [("time", toString (seen.size - 1)), ("term", jstr (clip (text free h) 420)),
    ("poly", jstr (polyText h 10)), ("value", jcx (h.at z0)),
    ("move", match move with | some m => jstr (if m < 1e-15 then "0" else sci m) | none => "null"),
    ("note", jstr stop), ("points", jarr (pts.toList.map jcx))]

end Lambda
end ImagpartLisp.Web
