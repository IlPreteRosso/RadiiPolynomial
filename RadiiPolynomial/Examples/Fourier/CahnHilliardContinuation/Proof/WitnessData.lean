import Mathlib.Tactic.Eval
import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial

/-! At build time the local interval certificate reconstructs a candidate
integer table from its signed packed product. The product and coefficient
size theorems check the reconstructed numbers independently. -/
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.WitnessData
open RadiiPolynomial.PackedPolynomial

private def digits (bits : Nat) (z : Int) (length : Nat) : Nat → Array Int
  | 0 => #[z]
  | depth+1 =>
    if length≤1 then #[z] else
    let left := length/2
    let shift := bits*left
    let split := z >>> shift
    let rem := z-(split <<< shift)
    let carry := if rem ≥ ((1:Int) <<< (shift-1)) then 1 else 0
    let high := split+carry
    (digits bits (z-(high <<< shift)) left depth) ++ (digits bits high (length-left) depth)

private def unpack (e : Expr) (bits length : Nat) : Array Int :=
  digits bits (e.packed bits) length (Nat.log2 length+1)

def read (text : String) : Array Int :=
  ((text.splitOn "\n").filter (· ≠ "")).toArray.map (fun s => s.toInt?.getD 0)

def cube (e : Expr) (bits width rows : Nat) : String := Id.run do
  let data:=unpack e bits (width*width*rows)
  let radius:=width/2
  let extent:=rows/2
  let mut out : Array String:=#[]
  for k in [:extent+1] do
    for m in [:radius+1] do
      for n in [:radius+1] do
        out:=out.push (toString data[n+radius+width*(m+radius+width*(k+extent))]!)
  return String.intercalate "\n" out.toList

def planes (e : Nat → Expr) (bits width rows : Nat) : String := Id.run do
  let radius:=width/2
  let mut out : Array String:=#[]
  for i in [:rows] do
    let data:=unpack (e i) bits (width*width)
    for m in [:radius+1] do
      for n in [:radius+1] do
        out:=out.push (toString data[n+radius+width*(m+radius)]!)
  return String.intercalate "\n" out.toList

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.WitnessData
