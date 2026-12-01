import RadiiPolynomial.Examples.Marchal.Proof.Archive.CenterOperands
import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial
import Mathlib.Data.Rat.Floor

/-! The Marchal γ anchor in the regenerated exact dyadic center.
The inputs are read from the exported author interval coefficient table.
Reflection and the order-three shift reduce the five scalar parameter series
to a, w(0), Δu₁(0), Δu₂(0)/√3, Δu₃(0). -/

namespace RadiiPolynomial.Examples.Marchal.Internal.PackedGamma

open RadiiPolynomial.PackedPolynomial
open Polynomial
open scoped BigOperators Polynomial

def aCoeff (n : ℤ) : ℤ := snap (interval 1 n)

def wCoeff (n : ℤ) : ℤ :=
  snap (interval 920 n) +
    ((List.range 70).map fun k => 2 * snap (interval (921+k) n)).sum

def evenShiftCoeff (row : ℕ) (n : ℤ) : ℤ :=
  ((List.range 70).map fun k =>
    if (k+1)%3 = 0 then 0 else 3 * snap (interval (row+71+k) n)).sum

def oddShiftCoeff (n : ℤ) : ℤ :=
  ((List.range 70).map fun k =>
    let j := (k+1)%3
    if j = 0 then 0 else (if j = 2 then 1 else -1) * snap (interval (216+k) n true)).sum

def arrayInp (f : ℤ → ℤ) : Array ℤ :=
  Array.ofFn fun j : Fin 41 => f ((j.val : ℤ) - 20)

def gammaNumerator : Expr :=
  let a := expressionTable (arrayInp aCoeff)
  let w := expressionTable (arrayInp wCoeff)
  let u1 := expressionTable (arrayInp (evenShiftCoeff 4))
  let u2 := expressionTable (arrayInp oddShiftCoeff)
  let u3 := expressionTable (arrayInp (evenShiftCoeff 286))
  let w2 := w.mul w
  let quad := (u1.mul u1).add (constMul 3 (u2.mul u2))
  let quartic := Expr.shift 20 (constMul scale (w2.mul quad))
  let quintic := (w2.mul a).mul (u3.mul u3)
  (quartic.add quintic).add (.shift 100 (.const (-scale^5)))

def expectedNum : Array ℤ :=
  (((include_str "../../data/replay/exact-gamma/gamma.numerator.tsv").splitOn "\n").filter (· ≠ "")).toArray.map
    fun line => line.toInt?.getD 0

def gammaDifference : Expr :=
  gammaNumerator.add (constMul (-1) (expressionTable expectedNum))

private theorem gammaCheck :
    gammaDifference.sizeBound < (2:ℤ)^640 ∧ gammaDifference.packed 640 = 0 := by
  native_decide

theorem input_shape : inputBoxes.size = 990*21 ∧ expectedNum.size = 201 := by native_decide

theorem gamma_polynomial_identity : gammaNumerator.poly = (expressionTable expectedNum).poly := by
  have h := gammaDifference.zero_of_check 640 gammaCheck.1 gammaCheck.2
  apply sub_eq_zero.mp
  simpa [gammaDifference, constMul, Expr.poly, sub_eq_add_neg] using h

end RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
