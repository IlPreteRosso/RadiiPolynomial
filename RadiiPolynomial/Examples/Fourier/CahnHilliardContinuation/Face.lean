import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Problem
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ClassicalBranch

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

/-- The enclosure of the regenerated Cahn–Hilliard family and its physical mass. -/
theorem neumann_branch_exists : NeumannBranchGoal := by
  obtain ⟨u, hu, hcover⟩ := Validation.regenerated_neumann_branch_exists
  exact ⟨(u : Family), cosine_state u, by simpa only [radius] using hu, hcover⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
