import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveLineReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TermBudget
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveValidation

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem gravity_symbol_le_one (q : ℝ) : whithamSymbol 0 q ≤ 1 := by
  suffices h : ∀ q : ℝ, 0 ≤ q → whithamSymbol 0 q ≤ 1 by
    have hs := h |q| (abs_nonneg q)
    rcases le_total 0 q with hq | hq
    · simpa [abs_of_nonneg hq] using hs
    · simpa [abs_of_nonpos hq, whithamSymbol_neg] using hs
  intro x hx
  by_cases xzero : x = 0
  · simp [whithamSymbol, xzero]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm xzero)
  simp only [whithamSymbol, ite_eq_right xzero, zero_mul, add_zero, mul_one]
  have ht : Real.tanh x / x ≤ 1 := (div_le_iff₀ hp).2 (by simpa using (tanh_enclosure hx).2)
  simpa using Real.sqrt_le_sqrt ht

theorem capillary_symbol_ge_one (q : ℝ) : 1 ≤ whithamSymbol 3 q := by
  suffices h : ∀ q : ℝ, 0 ≤ q → 1 ≤ whithamSymbol 3 q by
    have hs := h |q| (abs_nonneg q)
    rcases le_total 0 q with hq | hq
    · simpa [abs_of_nonneg hq] using hs
    · simpa [abs_of_nonpos hq, whithamSymbol_neg] using hs
  intro x hx
  by_cases xzero : x = 0
  · simp [whithamSymbol, xzero]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm xzero)
  have hratio : 1 / (1+x^2) ≤ Real.tanh x / x := by
    rw [le_div_iff₀ hp]
    simpa [mul_comm, div_eq_mul_inv] using (tanh_enclosure hx).1
  have hratio' : 1 / (1+3*x^2) ≤ Real.tanh x / x :=
    (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])).trans hratio
  have hh : 1 ≤ Real.tanh x / x * (1+3*x^2) := (div_le_iff₀ (by positivity)).1 hratio'
  simpa [whithamSymbol, xzero] using Real.sqrt_le_sqrt hh

def gravityTerms : WaveTerms gravityModel gravity (1/2) (-1) where
  family := gravityTermFamily
  width_pos := by decide
  traces := archive_projectionChecks.1
  tension_nonneg := by norm_num [gravityModel]
  lift_lower := gravity_lift_lower
  symbol_gap := gravity_hasSymbolGap
  sign := fun ξ => by
    change |whithamSymbol 0 (frequency ξ)-11/10| = (-1)*(whithamSymbol 0 (frequency ξ)-11/10)
    rw [abs_of_nonpos (by linarith [gravity_symbol_le_one (frequency ξ)]),neg_one_mul]
  sign_sq := by norm_num
  profile := gravity_profile_readback
  amplitudeBound := fun k => (gravityDerivativeSup k : ℝ)
  amplitude_nonneg := fun k => by cases k <;> norm_num [gravityDerivativeSup]
  amplitude := gravity_termProfile_sup
  localBound := fun k => by cases k <;> norm_num [gravityLocal,gravityModel,norm_div]

def capillaryTerms : WaveTerms capillaryModel capillary (1/4) 1 where
  family := capillaryTermFamily
  width_pos := by decide
  traces := archive_projectionChecks.2
  tension_nonneg := by norm_num [capillaryModel]
  lift_lower := capillary_lift_lower
  symbol_gap := capillary_hasSymbolGap
  sign := fun ξ => by
    change |whithamSymbol 3 (frequency ξ)-4/5| = 1*(whithamSymbol 3 (frequency ξ)-4/5)
    rw [abs_of_nonneg (by linarith [capillary_symbol_ge_one (frequency ξ)]),one_mul]
  sign_sq := by norm_num
  profile := capillary_profile_readback
  amplitudeBound := fun k => (capillaryDerivativeSup k : ℝ)
  amplitude_nonneg := fun k => by cases k <;> norm_num [capillaryDerivativeSup]
  amplitude := capillary_termProfile_sup
  localBound := fun k => by cases k <;> norm_num [gravityLocal,capillaryModel]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
