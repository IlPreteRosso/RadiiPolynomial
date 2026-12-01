import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteProducts

/-! The actual archived gravity residual computed with certified dyadic arithmetic. -/

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

set_option maxRecDepth 12000 in
theorem gravity_symbolDomains : SymbolDomains gravity := by
  unfold SymbolDomains
  native_decide

set_option maxRecDepth 12000 in
theorem gravity_periodic_mass_sq : finiteResidualMassSq gravity ≤ (1/10^24 : ℚ) := by
  native_decide

theorem gravity_finite_residual_bound :
    (∑ i : Fin (2*gravity.order+1), (WaveData.cosineMultiplicity i.val : ℝ) *
      (finiteResidual gravity i.val)^2) ≤ (1/10^24 : ℝ) := by
  apply (finiteResidual_mass_bound gravity (by decide) gravity_symbolDomains).trans
  have h := (Rat.cast_le (K := ℝ)).2 gravity_periodic_mass_sq
  push_cast at h
  exact h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
