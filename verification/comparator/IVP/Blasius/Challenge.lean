import Paper

namespace CostinTanveerBlasius

/-- Proposition 2 on `[0, 5/2]`, existence included: a solution of (4), (5) exists on `[0, 5/2]`,
and `F0` approximates it with its first two derivatives within the bounds (14). -/
theorem blasius_approximation : ∃ F dF ddF dddF : ℝ → ℝ,
    IsBlasiusSolution F dF ddF dddF ∧
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) := by
  sorry

/-- Every solution of (4), (5) on `[0, 5/2]` has the bounds (14). -/
theorem blasius_every_solution {F dF ddF dddF : ℝ → ℝ} (h : IsBlasiusSolution F dF ddF dddF) :
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) := by
  sorry

end CostinTanveerBlasius
