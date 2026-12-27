import Paper

namespace AmbroseEpitaxialGrowth

/-- The existence sentence of Theorem 1, page 8, in dimension 2, for the Fourier coefficients. For
`0 < α < 1` and data of mean zero with `∑ |k|² |h0_k| ≤ (1 - α) / (2 (2 - α))` there is a family
`h_k(t)`, continuous on `[0, ∞)`, that starts at `h0`, solves the equation in every mode at every
`t > 0`, and has `∑ |k|² sup_{t ≥ 0} exp (α t |k|) |h_k(t)|` finite. -/
theorem epitaxial_global_solution : ∀ α : ℝ, 0 < α → α < 1 → ∀ h0 : ℤ × ℤ → ℂ, IsData α h0 →
    ∃ h : ℤ × ℤ → ℝ → ℂ, IsSolution h0 h ∧ HasFiniteNorm α h := by
  sorry

end AmbroseEpitaxialGrowth
