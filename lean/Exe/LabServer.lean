import Std.Http
import ImagpartLisp.Web
/-!
# 実験室の Lean 版サーバー

`public/index.html` をそのまま配り、「Lisp」と「λ項」の計算だけを Lean に差し替える。
差し替えは、Python 版と共通の `web/lab.js` が行う。ほかの3画面は、元の JavaScript のまま動く。

* 手元のパソコンからしか接続できない（127.0.0.1 だけで待つ）。
* 計算は要求ごとに別のプロセスで行い、時間が来たら止める。止まらない式でもサーバーは落ちない。
-/
open Std Async
open Std Http Server
open ImagpartLisp

def limitMs : Nat := 10000

/-- 子プロセスとしての仕事：標準入力を読み、JSON を1つ書く。 -/
def worker (kind : String) : IO UInt32 := do
  let src ← (← IO.getStdin).readToEnd
  let out := match kind with
    | "lisp0" => Web.lisp false src
    | "lisp1" => Web.lisp true src
    | _ =>
      -- 1行目が歩数、2行目からが項
      let (n, t) := match src.splitOn "\n" with
        | n :: t => (n.toNat?.getD 0, "\n".intercalate t)
        | [] => (0, "")
      Web.Lambda.run (min n 2000) t
  (← IO.getStdout).putStr out
  return 0

/-- 計算を子プロセスに頼む。 -/
def compute (kind src : String) : IO String := do
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #["--worker", kind]
      stdin := .piped, stdout := .piped, stderr := .null }
  let (stdin, child) ← child.takeStdin
  try stdin.putStr src; stdin.flush catch _ => pure ()
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let t₀ ← IO.monoMsNow
  let rec wait (n : Nat) : IO (Option UInt32) := do
    if let some c ← child.tryWait then return some c
    match n with
    | 0 => return none
    | n + 1 =>
      if (← IO.monoMsNow) - t₀ > limitMs then return none
      IO.sleep 10
      wait n
  match ← wait limitMs with
  | some 0 => IO.ofExcept out.get
  | some _ => return Web.jerr "入れ子が深すぎて続けられません。止まらない計算かもしれません。"
  | none =>
    try child.kill catch _ => pure ()
    discard child.wait
    return Web.jerr s!"{limitMs / 1000} 秒で止めました。止まらない計算かもしれません。"

def script : String := include_str "../../web/lab.js"

/-- 元のページに、Lean につなぐ処理を足す。 -/
def page (html : String) : Except String String := do
  let edit (s old new : String) : Except String String :=
    if (s.splitOn old).length == 2 then .ok (s.replace old new)
    else .error s!"public/index.html に「{old}」がちょうど1つ必要です"
  let html ← edit html "connect-src 'none'" "connect-src 'self'"
  edit html "</body>" "<script src=\"lab.js\" data-engine=\"Lean\"></script>\n</body>"

structure Lab where
  html : String
  icon : ByteArray
  /-- 受け付ける Host。ほかのサイトからの呼び出しを防ぐ。 -/
  hosts : List String

instance : Handler Lab where
  onRequest lab req := do
    let header (n : String) := (Header.Name.ofString? n).bind fun n =>
      (req.line.headers.get? n).map toString
    let path := toString req.line.uri.path
    let plain := Response.ok |>.header! "Cache-Control" "no-store"
      |>.header! "X-Content-Type-Options" "nosniff"
    if !(header "host").any lab.hosts.contains then
      Response.withStatus .forbidden |>.text "この名前では接続できません"
    else match req.line.method, path with
      | .get, "/" | .get, "/index.html" => plain |>.html lab.html
      | .get, "/lab.js" =>
        plain |>.header! "Content-Type" "text/javascript; charset=utf-8" |>.bytes script.toUTF8
      | .get, "/icon.png" => plain |>.header! "Content-Type" "image/png" |>.bytes lab.icon
      | .post, "/api/lisp0" | .post, "/api/lisp1" | .post, "/api/lambda" =>
        -- 独自の見出しを求めると、ほかのサイトのページからは送れなくなる
        if (header "x-imagpart-lisp").isNone then
          Response.withStatus .forbidden |>.text "画面から使ってください"
        else
          let src : String ← req.body.readAll (maximumSize := some 100000)
          let task ← (IO.asTask (prio := .dedicated) (compute (path.drop 5).toString src) : BaseIO _)
          let out ← IO.ofExcept (← await task)
          plain |>.json out
      | _, _ => Response.notFound |>.text "ありません"

def findPublic : IO System.FilePath := do
  for d in ["../public", "public"] do
    if ← (System.FilePath.mk d / "index.html").pathExists then return d
  throw <| IO.userError "public/index.html が見つかりません。リポジトリの lean/ の中で実行してください。"

def main : List String → IO UInt32
  | ["--worker", kind] => worker kind
  | args => do
    let some port := (args.headD "8080").toNat? | IO.eprintln "使い方: lake exe lab_server [ポート番号]"; return 1
    if port == 0 || port > 65535 then IO.eprintln "ポート番号は 1 から 65535 です"; return 1
    let dir ← findPublic
    let html ← IO.ofExcept (page (← IO.FS.readFile (dir / "index.html")))
    let icon ← IO.FS.readBinFile (dir / "icon.png")
    let lab : Lab := { html, icon, hosts := [s!"127.0.0.1:{port}", s!"localhost:{port}"] }
    Async.block do
      let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port.toUInt16⟩
      let server ← Server.serve addr lab { maxConnections := 32, maxBodySize := 100000 }
      IO.println s!"実験室（Lean 版）: http://127.0.0.1:{port}/#lisp"
      IO.println "止めるには Ctrl+C を押してください。"
      (← IO.getStdout).flush
      server.waitShutdown
    return 0
