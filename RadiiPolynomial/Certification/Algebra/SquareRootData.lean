import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import RadiiPolynomial.Applications.Algebra.SquareRootExpressions
import Mathlib.Data.Fin.VecNotation

/-!
# Arithmetic bounds for the actual square-root equation

Transfer the norm bounds computed on finite descriptions to the preconditioned
residual and the signed derivative defect in the exact algebra.
-/

namespace RadiiPolynomial.SquareRoot

open MvPolyBridge.CompPoly

theorem bounds_of_exactDecoder {D A : Type*} [CommRing A] [Algebra ℝ A] [Norm A]
    {op : Ops D} {decode : D → A} (h : ExactDecoder op decode)
    (a c input : D) {Y Z C : ℝ}
    (hY : ‖decode (residual.evalWith op ![a, c, input])‖ ≤ Y)
    (hZ : ‖decode (defect.evalWith op ![a, c])‖ ≤ Z)
    (hC : ‖decode a‖ ≤ C) :
    ‖decode a * (decode c * decode c - decode input)‖ ≤ Y ∧
    ‖1 - 2 * decode a * decode c‖ ≤ Z ∧ ‖decode a‖ ≤ C := by
  rw [h.evalWith, evalBanach_residual] at hY
  rw [h.evalWith, evalBanach_defect] at hZ
  exact ⟨hY, hZ, hC⟩

end RadiiPolynomial.SquareRoot
