import Paper

namespace ChebyshevLoadCheck

/-- The expansion converges everywhere on the strip and can be integrated there. -/
theorem regularity {a : ℕ → ℝ} (ha : Admissible a) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun n : ℕ => a n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x)) ∧
    IntervalIntegrable (loadDensity a) MeasureTheory.volume (-1 : ℝ) 1 := by
  sorry

/-- The bound applies to every admissible infinite remainder. -/
theorem enclosure {a : ℕ → ℝ} (ha : Admissible a) :
    |load a - 17 / 30| ≤ 1 / 17500 := by
  sorry

/-- Opposite signs of the sixth-degree coefficient realize the two extreme loads. -/
theorem endpoints :
    (∃ a, Admissible a ∧ load a = 17 / 30 - 1 / 17500) ∧
    (∃ a, Admissible a ∧ load a = 17 / 30 + 1 / 17500) := by
  sorry

/-- The enclosure has width below the requested tolerance and no narrower interval works. -/
theorem optimal_width :
    (17 / 30 + 1 / 17500 : ℝ) - (17 / 30 - 1 / 17500) = 1 / 8750 ∧
    (1 / 8750 : ℝ) ≤ 1 / 5000 ∧
    ∀ lo hi : ℝ, (∀ a, Admissible a → load a ∈ Set.Icc lo hi) → 1 / 8750 ≤ hi - lo := by
  sorry

/-- First relaxing the weighted budget to unweighted mass gives this radius. -/
theorem unweighted_relaxation {a : ℕ → ℝ} (ha : WeightedAdmissible a) :
    |load a - 17 / 30| ≤ 1 / 560000 := by
  sorry

/-- Keeping the weights gives a smaller interval for the very same data. -/
theorem weighted_enclosure {a : ℕ → ℝ} (ha : WeightedAdmissible a) :
    |load a - 17 / 30| ≤ 1 / 1120000 := by
  sorry

/-- Both endpoints of the smaller interval occur. -/
theorem weighted_endpoints :
    (∃ a, WeightedAdmissible a ∧ load a = 17 / 30 - 1 / 1120000) ∧
    (∃ a, WeightedAdmissible a ∧ load a = 17 / 30 + 1 / 1120000) := by
  sorry

end ChebyshevLoadCheck
