import Paper

namespace SlabResponseCheck

/-- The symmetrized solution determines a bounded response. Compare two
approximations using the same state norm and all complex coefficient loads. -/
theorem linearized_slab : ∃ G : X →L[ℂ] X,
    (∀ x f, D x = Λ f ↔ x = G f) ∧ ‖G‖ ≤ 34 ∧
    (∀ f, ‖G f - B f‖ ≤ 13 / 500 * ‖G f‖) ∧
    (∀ q : ℝ, 0 ≤ q → ((∀ f, ‖G f - B f‖ ≤ q * ‖G f‖) ↔
      ‖ContinuousLinearMap.id ℂ X - M‖ ≤ q)) ∧
    ‖G - C‖ ≤ 1 / 118 ∧
    (∀ q : ℝ, 0 ≤ q → q < 1 → ¬ ∀ f, ‖G f - C f‖ ≤ q * ‖G f‖) := by
  sorry

end SlabResponseCheck
