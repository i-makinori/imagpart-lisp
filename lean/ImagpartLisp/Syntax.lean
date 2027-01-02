import ImagpartLisp.Kernel
/-! # S式の読み書き -/
namespace ImagpartLisp

/-- 読み込んだ直後のS式。名前はまだ番号になっていない。 -/
inductive SExp where
  | sym (s : String)
  | list (l : List SExp)
  deriving Inhabited, Repr

/-- 名前の表。番号は添字で、0 番が nil。 -/
abbrev Names := Array String

def Names.init : Names :=
  #["nil", "t", "quote", "atom", "eq", "car", "cdr", "cons", "cond", "lambda", "label"]

/-- 名前の番号。初めての名前なら表の最後に足す。 -/
def num (s : String) : StateM Names Nat := do
  let ns ← get
  match ns.idxOf? s with
  | some i => return i
  | none => set (ns.push s); return ns.size

def tokens (src : String) : List String :=
  let flush (cur : List Char) (out : List String) : List String :=
    if cur.isEmpty then out else String.ofList cur.reverse :: out
  let (cur, out) := src.toList.foldl (init := (([] : List Char), ([] : List String)))
    fun (cur, out) c =>
      if c == '(' || c == ')' || c == '\'' then ([], c.toString :: flush cur out)
      else if c.isWhitespace then ([], flush cur out)
      else (c :: cur, out)
  (flush cur out).reverse

mutual
partial def readOne : List String → Except String (SExp × List String)
  | [] => .error "式が途中で終わっています"
  | "'" :: ts => do
    let (x, ts) ← readOne ts
    return (.list [.sym "quote", x], ts)
  | "(" :: ts => readList ts #[]
  | ")" :: _ => .error "対応しない ) があります"
  | s :: ts => return (.sym s, ts)
partial def readList : List String → Array SExp → Except String (SExp × List String)
  | ")" :: ts, acc => return (.list acc.toList, ts)
  | ts, acc => do
    let (x, ts) ← readOne ts
    readList ts (acc.push x)
end

def parse (src : String) : Except String SExp := do
  match ← readOne (tokens src) with
  | (x, []) => return x
  | (_, t :: _) => .error s!"式の後ろに余分な {t} があります"

/-- プログラム中に直接書いた式を読む。 -/
def parse! (src : String) : SExp :=
  match parse src with
  | .ok x => x
  | .error m => panic! m

/-- S式を `V` の値にする。名前の番号を Python 版とそろえるため、リストは後ろから読む。 -/
partial def build {V : Type} [Kernel V] [Inhabited V] : SExp → StateM Names V
  | .sym s => return Kernel.atomN (← num s)
  | .list l => do
    let mut r : V := Kernel.atomN 0
    for x in l.reverse do r := Kernel.cons (← build x) r
    return r

def SExp.q (x : SExp) : SExp := .list [.sym "quote", x]

/-- 表示。`Poly` は先に `Poly.toTree?` で木に戻す。 -/
partial def Tree.show (ns : Names) : Tree → String
  | .atom n => ns.getD n s!"#{n}"
  | t => go t []
where
  go : Tree → List String → String
    | .cons a b, acc => go b (Tree.show ns a :: acc)
    | .atom n, acc =>
      let body := " ".intercalate acc.reverse
      if n == 0 then s!"({body})" else s!"({body} . {ns.getD n s!"#{n}"})"

/-- 多項式を読んで木に戻す。S式でない多項式には `none`。 -/
partial def Poly.toTree? (h : Poly) : Option Tree :=
  match h with
  | [] => some .nil
  | [(1, c)] => if c > 0 then some (.atom c.toNat) else none
  | (0, 1) :: _ => do
    let a ← (Poly.car h).toTree?
    let b ← (Poly.cdr h).toTree?
    return .cons a b
  | _ => none

def Poly.show (ns : Names) (h : Poly) : String :=
  match h.toTree? with
  | some t => t.show ns
  | none => s!"（S式ではない多項式 {repr h}）"

end ImagpartLisp
