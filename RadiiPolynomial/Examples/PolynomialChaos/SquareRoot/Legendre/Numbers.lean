import RadiiPolynomial.Algebra.Polynomial.Legendre.GauntCoefficients
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.PrintedData

/-!
# Exact arithmetic in the Legendre basis

The finite products use the full support of the Gaunt columns. In particular,
neither the preconditioned residual nor the signed defect is projected to the six
degrees of the printed data.
-/

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial.Legendre (gaunt gaunt_eq_zero_of_add_lt)

/-- Finite Legendre coefficients in ascending degree, padded by zeros. -/
structure Coefficients where
  /-- Number of stored entries. -/
  size : ℕ
  /-- The stored coefficients, indexed from degree zero. -/
  values : Fin size → ℚ

namespace Coefficients

/-- Read the coefficient of degree `k`, returning zero beyond the stored entries. -/
def coeff (a : Coefficients) (k : ℕ) : ℚ :=
  if hk : k < a.size then a.values ⟨k, hk⟩ else 0

/-- Degrees at or above the stored length have zero coefficient. -/
@[simp] theorem coeff_of_le (a : Coefficients) {k : ℕ} (hk : a.size ≤ k) : a.coeff k = 0 :=
  dite_eq_right (not_lt.mpr hk)

/-- Subtract coefficient by coefficient, padding the shorter input by zeros. -/
def subtract (a b : Coefficients) : Coefficients :=
  ⟨max a.size b.size, fun k => a.coeff k - b.coeff k⟩

/-- Subtraction gives the difference of coefficients at every degree. -/
@[simp] theorem coeff_subtract (a b : Coefficients) (k : ℕ) :
    (a.subtract b).coeff k = a.coeff k - b.coeff k := by
  by_cases hk : k < max a.size b.size
  · exact dite_eq_left hk
  · rw [coeff_of_le _ (Nat.le_of_not_lt hk), coeff_of_le _ (by omega), coeff_of_le _ (by omega),
      sub_self]

/-- Scale all coefficients by the rational number `q`. -/
def scale (q : ℚ) (a : Coefficients) : Coefficients :=
  ⟨a.size, fun k => q * a.values k⟩

/-- Scaling commutes with coefficient extraction, including outside the support. -/
@[simp] theorem coeff_scale (q : ℚ) (a : Coefficients) (k : ℕ) :
    (a.scale q).coeff k = q * a.coeff k := by
  by_cases hk : k < a.size <;> simp [scale, coeff, hk]

/-- Multiply finite vectors using the full degree range of the Gaunt table. -/
def product (a b : Coefficients) : Coefficients :=
  ⟨a.size + b.size - 1, fun k =>
    ∑ m ∈ Finset.range a.size, ∑ n ∈ Finset.range b.size,
      (a.coeff m * b.coeff n) * gaunt m n k.val⟩

/-- The Gaunt sum gives each output coefficient, including zeros past the degree bound. -/
@[simp] theorem coeff_product (a b : Coefficients) (k : ℕ) :
    (a.product b).coeff k =
      ∑ m ∈ Finset.range a.size, ∑ n ∈ Finset.range b.size,
        (a.coeff m * b.coeff n) * gaunt m n k := by
  by_cases hk : k < (a.product b).size
  · exact dite_eq_left hk
  · rw [coeff_of_le _ (Nat.le_of_not_lt hk)]
    symm
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    simp only [Finset.mem_range] at hm hn
    change ¬k < a.size + b.size - 1 at hk
    rw [gaunt_eq_zero_of_add_lt (by omega : m + n < k), mul_zero]

/-- Sum the absolute values in the stored row. -/
def mass (a : Coefficients) : ℚ := ∑ k ∈ Finset.range a.size, |a.coeff k|

end Coefficients

/-- The six signed center coefficients from Table 1. -/
def centerData : Coefficients := ⟨6, printedCenterCoeffs⟩
/-- The six approximate inverse coefficients from Table 1. -/
def inverseData : Coefficients := ⟨6, printedInverseCoeffs⟩
/-- The input coefficients in the original Legendre basis. -/
def inputData : Coefficients := ⟨6, printedInputCoeffs⟩
/-- The finite coefficient vector of the constant polynomial one. -/
def oneData : Coefficients := ⟨1, ![1]⟩

/-- The center's squared-equation residual multiplied by the approximate inverse. -/
def residualData : Coefficients :=
  inverseData.product ((centerData.product centerData).subtract inputData)
/-- The signed defect of the preconditioned derivative at the center. -/
def defectData : Coefficients := oneData.subtract ((inverseData.product centerData).scale 2)
/-- The center with its degree-zero coefficient removed. -/
def centerTailData : Coefficients := centerData.subtract (oneData.scale (centerData.coeff 0))

set_option maxRecDepth 4096 in
/-- The residual, defect and inverse pass the numerical caps, and the center's
constant coefficient exceeds its tail mass by more than the radius `0.074`. -/
theorem numeric_caps :
    residualData.mass ≤ 0.0651 ∧ defectData.mass ≤ 0.07545 ∧ inverseData.mass ≤ 0.5919 ∧
      0.074 < centerData.coeff 0 - centerTailData.mass := by
  native_decide

end ChaosSquareRoot.Legendre
