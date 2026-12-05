import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.PrintedData
import RadiiPolynomial.Algebra.Polynomial.CompPoly.FiniteOps
import RadiiPolynomial.Applications.Algebra.SquareRootExpressions

/-!
# Square root of a polynomial chaos input: exact data

The center, approximate inverse and input polynomial of Breden's Table 1 are shared in
`PrintedData` (arXiv:2203.02404, Proposition 2.16 and Remark 2.17). This module evaluates
them exactly at the finite Laurent generator
`(z + z⁻¹) / 2`, presented as a `FinCoeff ℤ ℚ` atom list. One `native_decide` checks the support
and the ℓ¹ mass of the residual, the defect, the inverse and the tail of the center, and a lower
bound on the constant coefficient of the center.
-/

open MvPolyBridge
open scoped BigOperators

namespace ChaosSquareRoot

/-- The value `2` of the finite Laurent presentation: the constant `2` at the index `0`. -/
scoped instance ofNatTwo : OfNat (FinCoeff ℤ ℚ) 2 := ⟨FinCoeff.const 2⟩

/-- The ℓ¹ mass of the coefficients with index in `[-N, N]`. -/
def normOn (N : ℕ) (a : FinCoeff ℤ ℚ) : ℚ :=
  ∑ i : Fin (2 * N + 1), |a.coeff ((i : ℕ) - (N : ℤ))|

/-- Every atom has its index in `[-N, N]`. -/
def bounded (N : ℕ) (a : FinCoeff ℤ ℚ) : Bool :=
  a.atoms.all fun x => decide (-(N : ℤ) ≤ x.1 ∧ x.1 ≤ N)

/-- The coefficients of a list with indices in `[-N, N]` vanish outside `[-N, N]`. -/
theorem coeff_zero_of_outside (a : FinCoeff ℤ ℚ) {N : ℕ} (ha : bounded N a)
    {k : ℤ} (hk : k < -(N : ℤ) ∨ (N : ℤ) < k) : a.coeff k = 0 := by
  obtain ⟨l⟩ := a
  unfold bounded at ha
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hx : x.1 ≠ k := by
      intro h
      rcases hk with h' | h' <;> omega
    simp only [FinCoeff.coeff, List.foldr_cons, hx, ite_false]
    exact ih ha.2

/-- The finite Laurent generator `(z + z⁻¹) / 2`. -/
def qGenerator : FinCoeff ℤ ℚ := ⟨[(1, 1 / 2), (-1, 1 / 2)]⟩
/-- The center at the finite Laurent generator. -/
def qCenter : FinCoeff ℤ ℚ := sourceCenter qGenerator
/-- The approximate inverse at the finite Laurent generator. -/
def qInverse : FinCoeff ℤ ℚ := sourceInverse qGenerator
/-- The input at the finite Laurent generator. -/
def qInput : FinCoeff ℤ ℚ := sourceInput qGenerator

/-- The constant Laurent coefficient of the center. -/
def centerConstant : ℚ := 88658010268406021 / 64000000000000000

/-- The preconditioned residual `a (c c − input)`. -/
def residualQ : FinCoeff ℤ ℚ :=
  RadiiPolynomial.SquareRoot.residual.evalWith FinCoeff.ops ![qInverse, qCenter, qInput]
/-- The signed defect `1 − 2 a c`. -/
def defectQ : FinCoeff ℤ ℚ :=
  RadiiPolynomial.SquareRoot.defect.evalWith FinCoeff.ops ![qInverse, qCenter]
/-- The center minus its constant coefficient. -/
def tailQ : FinCoeff ℤ ℚ := qCenter - FinCoeff.const centerConstant

set_option maxRecDepth 4000 in
/-- Supports and ℓ¹ masses of the residual, the defect, the inverse and the tail of the center,
and a lower bound on the constant coefficient of the center. -/
theorem exact_table_checks :
    bounded 15 residualQ ∧ normOn 15 residualQ < 0.0651 ∧
    bounded 10 defectQ ∧ normOn 10 defectQ < 0.07545 ∧
    bounded 5 qInverse ∧ normOn 5 qInverse < 0.5919 ∧
    bounded 5 tailQ ∧ normOn 5 tailQ < 0.6043 ∧
    1.3852 < centerConstant := by
  native_decide

end ChaosSquareRoot
