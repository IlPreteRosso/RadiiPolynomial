import Paper
import RadiiPolynomial.Examples.Fourier.Exponential.Response

namespace SlabResponseCheck

/-- The symmetrized solution determines a bounded response. Compare two
approximations using the same state norm and all complex coefficient loads. -/
theorem linearized_slab : ∃ G : X →L[ℂ] X,
    (∀ x f, D x = Λ f ↔ x = G f) ∧ ‖G‖ ≤ 34 ∧
    (∀ f, ‖G f - B f‖ ≤ 13 / 500 * ‖G f‖) ∧
    (∀ q : ℝ, 0 ≤ q → ((∀ f, ‖G f - B f‖ ≤ q * ‖G f‖) ↔
      ‖ContinuousLinearMap.id ℂ X - M‖ ≤ q)) ∧
    ‖G - C‖ ≤ 1 / 118 ∧
    (∀ q : ℝ, 0 ≤ q → q < 1 → ¬ ∀ f, ‖G f - C f‖ ≤ q * ‖G f‖) :=
  ⟨FourierExponential.linearResponse, FourierExponential.linearResponse_iff,
    FourierExponential.norm_linearResponse, FourierExponential.relative_error,
    fun _ hq => FourierExponential.relative_iff_defect hq,
    FourierExponential.truncation_contrast⟩

end SlabResponseCheck
