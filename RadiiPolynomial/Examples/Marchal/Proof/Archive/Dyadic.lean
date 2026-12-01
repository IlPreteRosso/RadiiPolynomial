import Std

/-! The exact inverse uses canonical Base64 as a portable
ASCII representation. Decoding is local and deterministic. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Archive

@[inline] private def digit (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b-65)
  else if 97 ≤ b && b ≤ 122 then some (b-97+26)
  else if 48 ≤ b && b ≤ 57 then some (b-48+52)
  else if b == 43 then some 62
  else if b == 47 then some 63
  else none

/-- Decode one unbroken canonical Base64 string, with padding at the end. -/
def base64 (input : String) : Option ByteArray := do
  let src := input.toUTF8
  guard (src.size % 4 = 0)
  let size := src.size / 4
  let mut out := ByteArray.emptyWithCapacity (3*size)
  for q in [:size] do
    let i := 4*q
    let a ← digit src[i]!
    let b ← digit src[i+1]!
    let c := src[i+2]!
    let d := src[i+3]!
    out := out.push (a*4 + b/16)
    if c == 61 then
      guard (q+1 == size && d == 61 && b%16 == 0)
    else
      let s ← digit c
      out := out.push (b*16 + s/4)
      if d == 61 then
        guard (q+1 == size && s%4 == 0)
      else
        let t ← digit d
        out := out.push (s*64+t)
  return out

@[inline] private def varNat (bytes : ByteArray) (start : Nat) : Option (Nat × Nat) := do
  let mut result := 0
  let mut i := start
  for k in [:19] do
    let b ← if h : i < bytes.size then some bytes[i].toNat else none
    i := i+1
    result := result + ((b % 128) <<< (7*k))
    if b < 128 then
      guard (k == 0 || b != 0)
      return (result,i)
  none

private def signed (n : Nat) : Int :=
  if n % 2 == 0 then Int.ofNat (n/2) else Int.negSucc (n/2)

def inversePairs (entries : Nat) (input : String) : Option (Array (Int×Int)) := do
  let bytes ← base64 input
  let mut i := 0
  let mut out := Array.emptyWithCapacity entries
  for _ in [:entries] do
    let (a,start) ← varNat bytes i
    let (b,next) ← varNat bytes start
    out := out.push (signed a,signed b)
    i := next
  guard (i == bytes.size)
  return out


private def signedHex (n : Int) : String :=
  (if n<0 then "-" else "") ++ String.ofList (Nat.toDigits 16 n.natAbs)

private def readShardText (input : String) : Option String := do
  let bytes ← base64 input
  let mut index : Int := 0
  let mut lines : Array String := #[]
  let mut pos := 0
  while pos < bytes.size do
    let (delta,indexEnd) ← varNat bytes pos
    let (a,middle) ← varNat bytes indexEnd
    let (b,next) ← varNat bytes middle
    index := index + signed delta
    guard (0 ≤ index)
    let k := index.toNat
    let col := k/(286*101)
    let row := (k/101)%286
    let mode := k%101
    lines := lines.push s!"{col}\t{row}\t{mode}\t{signedHex (signed a)}\t{signedHex (signed b)}\n"
    pos := next
  return String.join lines.toList

/-- Canonical text for the existing shard-check interface. -/
def shardText (armor : String) : String := (readShardText armor).getD ""

end RadiiPolynomial.Examples.Marchal.Internal.Archive
