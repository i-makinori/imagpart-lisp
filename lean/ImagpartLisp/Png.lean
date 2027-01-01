/-!
# PNG の書き出し（外部ライブラリなし）

圧縮は、固定ハフマン符号と、直前の一致だけを見る簡単な LZ77。
-/
namespace ImagpartLisp

/-- 24 ビットの画像。左上から右へ、上から下へ。 -/
structure Image where
  w : Nat
  h : Nat
  data : ByteArray

namespace Png

def crcTable : Array UInt32 := Id.run do
  let mut t := #[]
  for n in [0:256] do
    let mut c : UInt32 := n.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    t := t.push c
  return t

def crc32 (b : ByteArray) : UInt32 :=
  (b.foldl (fun c x => crcTable[((c ^^^ x.toUInt32) &&& 0xFF).toNat]! ^^^ (c >>> 8)) (0xFFFFFFFF : UInt32))
    ^^^ 0xFFFFFFFF

def adler32 (d : ByteArray) : UInt32 :=
  let (a, b) := d.foldl (fun (a, b) x =>
    let a := (a + x.toUInt32) % 65521
    (a, (b + a) % 65521)) ((1 : UInt32), (0 : UInt32))
  (b <<< 16) ||| a

def be32 (x : UInt32) : ByteArray :=
  ⟨#[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]⟩

structure Bits where
  out : ByteArray
  buf : UInt64 := 0
  n : UInt64 := 0

partial def Bits.flush (b : Bits) : Bits :=
  if b.n ≥ 8 then flush { out := b.out.push b.buf.toUInt8, buf := b.buf >>> 8, n := b.n - 8 } else b

/-- 下位ビットから順に `n` ビット書く。 -/
def Bits.put (b : Bits) (v : UInt64) (n : UInt64) : Bits :=
  Bits.flush { b with buf := b.buf ||| (v <<< b.n), n := b.n + n }

def rev (v : Nat) (n : Nat) : UInt64 := Id.run do
  let mut r := 0
  let mut v := v
  for _ in [0:n] do
    r := r * 2 + v % 2
    v := v / 2
  return r.toUInt64

/-- 固定ハフマン符号の表（ビット列、長さ）。 -/
def litTable : Array (UInt64 × UInt64) := Id.run do
  let mut t := #[]
  for s in [0:288] do
    t := t.push <|
      if s < 144 then (rev (0x30 + s) 8, 8)
      else if s < 256 then (rev (0x190 + (s - 144)) 9, 9)
      else if s < 280 then (rev (s - 256) 7, 7)
      else (rev (0xC0 + (s - 280)) 8, 8)
  return t

def lenBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExtra : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat :=
  #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,
    8193,12289,16385,24577]
def distExtra : Array Nat :=
  #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

/-- 長さ 0…258 → 符号の番号。 -/
def lenCode : Array Nat := Id.run do
  let mut t := #[]
  for l in [0:259] do
    let mut c := 0
    for i in [0:29] do
      if lenBase[i]! ≤ l then c := i
    t := t.push c
  return t

def distCode (d : Nat) : Nat :=
  let l := (d - 1).log2
  if d ≤ 2 then d - 1 else 2 * l + ((d - 1) >>> (l - 1)) % 2

def Bits.lit (b : Bits) (s : Nat) : Bits :=
  let (v, n) := litTable[s]!
  b.put v n

def Bits.copy (b : Bits) (len dist : Nat) : Bits :=
  let lc := lenCode[len]!
  let b := b.lit (257 + lc)
  let b := b.put (len - lenBase[lc]!).toUInt64 lenExtra[lc]!.toUInt64
  let dc := distCode dist
  let b := b.put (rev dc 5) 5
  b.put (dist - distBase[dc]!).toUInt64 distExtra[dc]!.toUInt64

partial def matchLen (d : ByteArray) (i j n : Nat) : Nat :=
  if n < 258 && j + n < d.size && d.get! (i + n) == d.get! (j + n) then matchLen d i j (n + 1) else n

partial def lz (d : ByteArray) (i : Nat) (head : Array Nat) (b : Bits) : Bits :=
  if i ≥ d.size then b
  else if i + 3 > d.size then lz d (i + 1) head (b.lit (d.get! i).toNat)
  else
    let k := ((d.get! i).toNat * 506832829 + (d.get! (i+1)).toNat * 2654435 +
      (d.get! (i+2)).toNat * 40503) >>> 5 &&& 0x7FFF
    let p := head[k]!            -- 1 ずらして保存。0 は「無し」
    let head := head.set! k (i + 1)
    let n := if p > 0 && i + 1 - p ≤ 32768 then matchLen d (p - 1) i 0 else 0
    if n ≥ 4 then lz d (i + n) head (b.copy n (i + 1 - p))
    else lz d (i + 1) head (b.lit (d.get! i).toNat)

def zlib (d : ByteArray) : ByteArray :=
  let b : Bits := { out := ⟨#[0x78, 0x01]⟩ }
  let b := b.put 3 3                        -- 最後のブロック、固定ハフマン
  let b := (lz d 0 (Array.replicate 32768 0) b).lit 256
  let b := b.put 0 7                        -- バイト境界まで 0 で埋める
  b.out ++ be32 (adler32 d)

def chunk (name : String) (body : ByteArray) : ByteArray :=
  let nb := name.toUTF8 ++ body
  be32 body.size.toUInt32 ++ nb ++ be32 (crc32 nb)

/-- 各行について、差の小さい方の予測（左 / 上）を選ぶ。 -/
def filtered (im : Image) : ByteArray := Id.run do
  let s := im.w * 3
  let mut out := ByteArray.emptyWithCapacity (im.h * (s + 1))
  for y in [0:im.h] do
    let mut a := ByteArray.emptyWithCapacity s
    let mut b := ByteArray.emptyWithCapacity s
    let mut ca := 0
    let mut cb := 0
    for x in [0:s] do
      let v := im.data.get! (y * s + x)
      let l := v - (if x ≥ 3 then im.data.get! (y * s + x - 3) else 0)
      let u := v - (if y ≥ 1 then im.data.get! (y * s + x - s) else 0)
      a := a.push l
      b := b.push u
      ca := ca + min l.toNat (256 - l.toNat)
      cb := cb + min u.toNat (256 - u.toNat)
    out := if ca ≤ cb then out.push 1 ++ a else out.push 2 ++ b
  return out

def encode (im : Image) : ByteArray :=
  ⟨#[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]⟩
  ++ chunk "IHDR" (be32 im.w.toUInt32 ++ be32 im.h.toUInt32 ++ ⟨#[8, 2, 0, 0, 0]⟩)
  ++ chunk "IDAT" (zlib (filtered im))
  ++ chunk "IEND" ⟨#[]⟩

def b64 : Array Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def base64 (d : ByteArray) : String := Id.run do
  let mut s := ""
  for k in [0:(d.size + 2) / 3] do
    let i := 3 * k
    let g := fun j => if j < d.size then (d.get! j).toNat else 0
    let v := g i * 65536 + g (i + 1) * 256 + g (i + 2)
    s := s.push b64[v / 262144]!
    s := s.push b64[v / 4096 % 64]!
    s := s.push (if i + 1 < d.size then b64[v / 64 % 64]! else '=')
    s := s.push (if i + 2 < d.size then b64[v % 64]! else '=')
  return s

end Png
end ImagpartLisp
