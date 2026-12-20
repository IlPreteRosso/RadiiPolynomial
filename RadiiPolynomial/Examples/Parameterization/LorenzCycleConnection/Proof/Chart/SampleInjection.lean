import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleCandidate

/-! The archived far bound is nonnegative; zero detection for each sampled order is
`decoded_candidate_injective` in `NominalDefect`. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

theorem archive_far_nonneg (o : Label) (n : ℕ) : 0≤farBound (center o) n := by
  have h : 0≤centerMass (center o) := by cases o <;> native_decide
  have hTail : 0≤tailDivisorBound (center o) n := by
    change 0≤(scale:ℚ)/((denomLower (center o) n:ℕ):ℚ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_nonneg h hTail

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
