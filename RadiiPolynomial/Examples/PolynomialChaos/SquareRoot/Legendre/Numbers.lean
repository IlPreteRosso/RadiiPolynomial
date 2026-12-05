import RadiiPolynomial.Algebra.Polynomial.FiniteDegreeRow
import RadiiPolynomial.Applications.Algebra.SquareRootExpressions
import RadiiPolynomial.Algebra.Polynomial.Legendre.GauntCoefficients
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.PrintedData

/-!
# Exact arithmetic in the Legendre basis

The finite products use the full support of the Gaunt columns. In particular,
neither the preconditioned residual nor the signed defect is projected to the six
degrees of the printed data.
-/

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial

private abbrev ops := DegreeRow.ops Legendre.gaunt

/-- The six signed center coefficients from Table 1. -/
def centerData : DegreeRow := ⟨6, printedCenterCoeffs⟩
/-- The six approximate inverse coefficients from Table 1. -/
def inverseData : DegreeRow := ⟨6, printedInverseCoeffs⟩
/-- The input coefficients in the original Legendre basis. -/
def inputData : DegreeRow := ⟨6, printedInputCoeffs⟩
/-- The finite coefficient vector of the constant polynomial one. -/
def oneData : DegreeRow := DegreeRow.const 1

/-- The center's squared-equation residual multiplied by the approximate inverse. -/
def residualData : DegreeRow :=
  SquareRoot.residual.evalWith ops ![inverseData, centerData, inputData]
/-- The signed defect of the preconditioned derivative at the center. -/
def defectData : DegreeRow := SquareRoot.defect.evalWith ops ![inverseData, centerData]
/-- The center with its degree-zero coefficient removed. -/
def centerTailData : DegreeRow := centerData.subtract (oneData.scale (centerData.coeff 0))

set_option maxRecDepth 4096 in
/-- The residual, defect and inverse pass the numerical caps, and the center's
constant coefficient exceeds its tail mass by more than the radius `0.074`. -/
theorem numeric_caps :
    residualData.mass ≤ 0.0651 ∧ defectData.mass ≤ 0.07545 ∧ inverseData.mass ≤ 0.5919 ∧
      0.074 < centerData.coeff 0 - centerTailData.mass := by
  native_decide

end ChaosSquareRoot.Legendre
