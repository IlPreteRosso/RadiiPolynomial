import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.CompactEncoding

import Std

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

/-- A stored matrix entry. `row` is zero-based in the decoded array. -/
structure Entry where
  row : Nat
  re : Int
  im : Int
  deriving Inhabited, DecidableEq, Repr

@[inline] private def hexNibble (b : UInt8) : Option UInt8 :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 97 + 10)
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 65 + 10)
  else none

private def decodeHex (input : String) : Option ByteArray := do
  let source := input.toUTF8
  guard (source.size % 2 = 0)
  let length := source.size / 2
  let mut bytes := ByteArray.emptyWithCapacity length
  for i in [:length] do
    let offset := 2 * i
    if h : offset + 1 < source.size then
      have hlo : offset < source.size := Nat.lt_trans (Nat.lt_succ_self offset) h
      let hi ← hexNibble source[offset]
      let lo ← hexNibble source[offset + 1]
      bytes := bytes.push (hi * 16 + lo)
    else
      return ← none
  return bytes

/-- Little-endian base-128 integer with the canonical `UInt64` encoding. -/
@[inline] private def readVarint (bytes : ByteArray) (start : Nat) : Option (Nat × Nat) := do
  let mut pos := start
  let mut value := 0
  let mut factor := 1
  for i in [:10] do
    let byte ← if h : pos < bytes.size then some bytes[pos].toNat else none
    pos := pos + 1
    if byte < 128 then
      guard (i = 0 ∨ byte ≠ 0)
      guard (i < 9 ∨ byte ≤ 1)
      return (value + byte * factor, pos)
    value := value + (byte - 128) * factor
    factor := factor * 128
  none

@[inline] private def unzigzag (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

private def readColumn (dimension : Nat) (bytes : ByteArray) (start : Nat) :
    Option (List Entry × Nat) := do
  let (count, afterCount) ← readVarint bytes start
  guard (count ≤ dimension)
  let mut pos := afterCount
  let mut previous := 0
  let mut entries := []
  for _ in [:count] do
    let (delta, afterDelta) ← readVarint bytes pos
    guard (0 < delta)
    let row := previous + delta
    guard (row ≤ dimension)
    let (re, afterRe) ← readVarint bytes afterDelta
    let (im, afterIm) ← readVarint bytes afterRe
    entries := ⟨row - 1, unzigzag re, unzigzag im⟩ :: entries
    pos := afterIm
    previous := row
  return (entries.reverse, pos)

@[inline] def mirrorIndex (i : Nat) : Nat :=
  if i < 1206 then 603*(i/603)+3*(200-(i%603)/3)+i%3
  else i

private def reflectColumn (es : List Entry) : List Entry :=
  (es.map (fun e => ⟨mirrorIndex e.row, e.re, -e.im⟩)).mergeSort (fun a b => a.row ≤ b.row)

/-- Recover the complete, row-ordered sparse columns from the canonical packet. -/
def reflectedColumns (dimension : Nat) (input : String) : Option (Array (List Entry)) := do
  guard (dimension == 603 || dimension == 1208)
  let bytes ← RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.base64 input
  let mut columns := Array.emptyWithCapacity dimension
  let mut pos := 0
  for j in [:dimension] do
    let mirror := mirrorIndex j
    if j ≤ mirror then
      let (es, next) ← readColumn dimension bytes pos
      pos := next
      columns := columns.push es
    else
      let previous ← columns[mirror]?
      columns := columns.push (reflectColumn previous)
  guard (pos == bytes.size)
  return columns

/-- Decode exactly `dimension` columns. Each chunk ends at a column boundary. -/
def readChunks (dimension : Nat) (chunks : Array String) : Option (Array (List Entry)) := do
  if chunks.size == 1 then
    let chunk := chunks[0]!
    if chunk.startsWith "reflect:" then
      return ← reflectedColumns dimension (chunk.drop 8).toString
  let mut columns := #[]
  for chunk in chunks do
    let bytes ← decodeHex chunk
    let mut pos := 0
    for _ in [:min bytes.size (dimension - columns.size)] do
      if pos = bytes.size then break
      let (entries, next) ← readColumn dimension bytes pos
      columns := columns.push entries
      pos := next
    guard (pos = bytes.size)
  guard (columns.size = dimension)
  return columns

example : readChunks 3 #["02010E0102FF010600", "01020003"] =
    some #[[⟨0, 7, -1⟩, ⟨2, -128, 3⟩], [], [⟨1, 0, -2⟩]] := by
  decide +kernel

example : readChunks 1 #["0101ffffffffffffffffff01feffffffffffffffff01"] =
    some #[[⟨0, -9223372036854775808, 9223372036854775807⟩]] := by
  decide +kernel

example : readChunks 1 #["00x0"] = none ∧ readChunks 1 #["0"] = none ∧
    readChunks 1 #["80"] = none ∧ readChunks 1 #["010102"] = none := by
  decide +kernel

example : readChunks 1 #["02"] = none ∧ readChunks 1 #["01000000"] = none ∧
    readChunks 1 #["01020000"] = none ∧ readChunks 1 #["8000"] = none ∧
    readChunks 1 #["0101ffffffffffffffffff0200"] = none ∧
    readChunks 1 #["0101ffffffffffffffffffff0100"] = none := by
  decide +kernel

example : readChunks 1 #["0000"] = none ∧ readChunks 2 #["00"] = none ∧
    readChunks 1 #["0101", "0002"] = none ∧ readChunks 0 #[] = some #[] := by
  decide +kernel

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
