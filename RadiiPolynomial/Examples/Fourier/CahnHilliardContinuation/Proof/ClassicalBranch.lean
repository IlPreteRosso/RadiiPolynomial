import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.BranchExistence
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ClassicalProfile

/-! The regenerated enclosure in physical space. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

theorem regenerated_neumann_branch_exists :
    ∃ u : CosineCoefficients, ‖(u:Family)-approximation‖ < radius ∧
      ∀ p ∈ region, ∃ s ∈ square, pinchedSource s=p ∧
      let f := profile (slice s (u:Family))
      ContDiff ℝ 2 f ∧ deriv f 0=0 ∧ deriv f 1=0 ∧
        (∀ y : ℝ, deriv (deriv f) y + p.2*(f y - f y^3 - p.1)=0) ∧
        |(∫ y in (0:ℝ)..1, f y) -
          (∫ y in (0:ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693 := by
  obtain ⟨u,hu,hcover⟩ := regenerated_branch_exists
  refine ⟨u,hu,fun p hp => ?_⟩
  obtain ⟨s,hs,he,hsteady,hmass⟩ := hcover p hp
  have hcos := cosine_slice hs (cosine_state u)
  obtain ⟨hC,h0,h1,hODE⟩ := steadyMode_classical _ _ hcos hsteady
  exact ⟨s,hs,he,hC,h0,h1,hODE,hmass⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
