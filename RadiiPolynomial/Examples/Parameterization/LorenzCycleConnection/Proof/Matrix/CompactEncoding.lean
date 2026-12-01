import Std

/-! The archived dyadic witnesses use canonical Base64 as a portable
ASCII representation. Decoding is local and deterministic. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive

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

/-- Interpret little-endian binary64 exactly as integers on the grid 2⁻¹⁰⁴.
Nonfinite and off-grid values are rejected. -/
def binary64Grid104 (input : String) : Option (Array Int) := do
  let src ← base64 input
  guard (src.size % 8 = 0)
  let size := src.size / 8
  let mut out := Array.emptyWithCapacity size
  for i in [:size] do
    let k := i*8
    let mut bits : UInt64 := 0
    for j in [:8] do
      bits := bits ||| (src[k+j]!.toUInt64 <<< (8*j).toUInt64)
    let rawExponent := ((bits >>> 52) &&& 2047).toNat
    guard (rawExponent < 2047)
    let fraction := (bits &&& 4503599627370495).toNat
    let mantissa := if rawExponent == 0 then fraction else fraction+4503599627370496
    let exponent := max 1 rawExponent
    let value ← if 971 ≤ exponent then some (mantissa*2^(exponent-971))
      else
        let denominator := 2^(971-exponent)
        if mantissa % denominator == 0 then some (mantissa/denominator) else none
    let z : Int := if bits >>> 63 == 0 then (value : Int) else -(value : Int)
    out := out.push z
  return out

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive
