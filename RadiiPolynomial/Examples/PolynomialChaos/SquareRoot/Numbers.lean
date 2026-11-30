import RadiiPolynomial.Algebra.Polynomial.CompPoly.Finite

/-!
# Square root of a polynomial chaos input: exact data

The data of Table 1 of Breden (arXiv:2203.02404, Proposition 2.16 and Remark 2.17): the printed
Legendre coefficients of the center and of the approximate inverse, and the input
`2 − P₁ − P₅ / 2`. Their polynomials are evaluated exactly at the finite Laurent generator
`(z + z⁻¹) / 2`, presented as a `FinCoeff ℤ ℚ` atom list. One `native_decide` checks the support
and the ℓ¹ mass of the residual, the defect, the inverse and the tail of the center, and a lower
bound on the constant coefficient of the center.
-/

open MvPolyBridge
open scoped BigOperators

namespace ChaosSquareRoot

/-- Legendre's recurrence, evaluated in a rational algebra. -/
def legendre {A : Type*} [One A] [Mul A] [Sub A] [SMul ℚ A] (t : A) : ℕ → A
  | 0 => 1
  | 1 => t
  | n + 2 =>
    ((n + 2 : ℚ)⁻¹) • (((2 * (n + 1) + 1 : ℚ)) • (t * legendre t (n + 1)) -
      (n + 1 : ℚ) • legendre t n)

/-- The center printed in Table 1, retaining the printed decimals exactly. -/
def sourceCenter {A : Type*} [One A] [Mul A] [Sub A] [SMul ℚ A] (t : A) : A :=
  (1.397466142483791 : ℚ) • legendre t 0 -
  (0.361966926543100 : ℚ) • legendre t 1 -
  (0.034437671606020 : ℚ) • legendre t 2 -
  (0.010225992059514 : ℚ) • legendre t 3 -
  (0.025424456095587 : ℚ) • legendre t 4 -
  (0.184395889766637 : ℚ) • legendre t 5

/-- The approximate inverse multiplier printed in Table 1. -/
def sourceInverse {A : Type*} [One A] [Mul A] [Add A] [Sub A] [SMul ℚ A] (t : A) : A :=
  (0.367312683971841 : ℚ) • legendre t 0 +
  (0.100133468883877 : ℚ) • legendre t 1 +
  (0.030295726801934 : ℚ) • legendre t 2 +
  (0.014887942068709 : ℚ) • legendre t 3 +
  (0.023944696446413 : ℚ) • legendre t 4 +
  (0.055318422290860 : ℚ) • legendre t 5

/-- The input `2 − P₁ − P₅ / 2` of the square root. -/
def sourceInput {A : Type*} [One A] [OfNat A 2] [Mul A] [Sub A] [SMul ℚ A] (t : A) : A :=
  2 - legendre t 1 - (1 / 2 : ℚ) • legendre t 5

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
def residualQ : FinCoeff ℤ ℚ := qInverse * (qCenter * qCenter - qInput)
/-- The signed defect `1 − 2 a c`. -/
def defectQ : FinCoeff ℤ ℚ := 1 - 2 * qInverse * qCenter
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
