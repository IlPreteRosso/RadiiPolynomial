import Paper
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.Analytic

namespace AmbroseEpitaxialGrowth

theorem epitaxial_global_solution : ∀ α : ℝ, 0 < α → α < 1 → ∀ h0 : ℤ × ℤ → ℂ, IsData α h0 →
    ∃ h : ℤ × ℤ → ℝ → ℂ, IsSolution h0 h ∧ HasFiniteNorm α h :=
  RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.epitaxial_global_solution

end AmbroseEpitaxialGrowth
