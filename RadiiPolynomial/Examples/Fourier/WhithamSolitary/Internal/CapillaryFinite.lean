import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteProducts

/-! The actual archived capillary residual computed with certified dyadic arithmetic. -/

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

set_option maxRecDepth 12000 in
theorem capillary_symbolDomains : SymbolDomains capillary := by
  unfold SymbolDomains
  native_decide

set_option maxRecDepth 12000 in
theorem capillary_periodic_mass_sq : finiteResidualMassSq capillary ≤ (1/10^24 : ℚ) := by
  native_decide

theorem capillary_finite_residual_bound :
    (∑ i : Fin (2*capillary.order+1), (WaveData.cosineMultiplicity i.val : ℝ) *
      (finiteResidual capillary i.val)^2) ≤ (1/10^24 : ℝ) := by
  apply (finiteResidual_mass_bound capillary (by decide) capillary_symbolDomains).trans
  have h := (Rat.cast_le (K := ℝ)).2 capillary_periodic_mass_sq
  push_cast at h
  exact h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
