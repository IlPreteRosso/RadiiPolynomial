import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial
import Mathlib.Data.Rat.Floor

/-! Exact binary64 input boxes and their dyadic center. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.PackedGamma

open RadiiPolynomial.PackedPolynomial
open Polynomial
open scoped BigOperators Polynomial

def scale : ℤ := 2^80

def readHex (s : String) : ℕ :=
  s.foldl (fun a c => 16*a + if c.toNat < 97 then c.toNat - 48 else c.toNat - 87) 0

/-- Exact binary64 decoding for finite values, including subnormals. -/
def asRat (s : String) : ℚ :=
  let v := readHex s
  let exp := (v / 2^52) % 2048
  let mantissa : ℕ := v % 2^52 + (if exp = 0 then 0 else 2^52)
  let numerator : ℤ := if v / 2^63 = 0 then (mantissa : ℤ) else -(mantissa : ℤ)
  if exp ≥ 1075 then (numerator : ℚ) * (2 : ℚ)^(exp - 1075)
  else (numerator : ℚ) / (2 : ℚ)^(1075 - max exp 1)

def inputBoxes : Array (ℚ × ℚ × ℚ × ℚ) :=
  ((((include_str "../../data/replay/julia/branch-interval-input.tsv").splitOn "\n").drop 1).filter
    (· ≠ "")).toArray.map fun line =>
      let cols := (line.splitOn "\t").toArray
      (asRat cols[2]!, asRat cols[3]!, asRat cols[4]!, asRat cols[5]!)

def interval (row : ℕ) (n : ℤ) (imaginary : Bool := false) : ℚ × ℚ :=
  let (rlo, rhi, ilo, ihi) := inputBoxes[((row-1)*21+n.natAbs)]!
  if imaginary then (ilo,ihi) else (rlo,rhi)

def snap (pair : ℚ × ℚ) : ℤ :=
  ⌊(pair.1 + pair.2) * (scale : ℚ) / 2 + 1/2⌋

def expressionTable (a : Array ℤ) : Expr := table a 0 (Nat.log2 a.size + 1)
def constMul (c : ℤ) (e : Expr) : Expr := (.const c : Expr).mul e

end RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
