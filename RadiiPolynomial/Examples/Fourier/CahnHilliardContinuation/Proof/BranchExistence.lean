import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ExceptionalDefect
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PhysicalFiniteColumns

/-! The decoded, regenerated two-parameter enclosure and its physical mass. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

theorem snapped_columns :
    ∀ j ≤ 60, ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j)‖ ≤ 0.3*columnWeight j := by
  intro j hj
  by_cases h : j ∈ exceptions
  · obtain ⟨e,he⟩ := exceptional_lookup ⟨j,by omega⟩ h
    rw [← show actualJ e=j from he]
    exact exceptional_actual_columns e
  · exact coarse_actual_columns j hj h

theorem regenerated_branch_exists :
    ∃ u : CosineCoefficients, ‖(u:Family)-approximation‖ < radius ∧
      ∀ p ∈ region, ∃ s ∈ square, pinchedSource s=p ∧ SteadyMode p (slice s (u:Family)) ∧
      |(∫ y in (0:ℝ)..1, profile (slice s (u:Family)) y) -
        (∫ y in (0:ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693 :=
  physical_of_finite_snapped_columns snapped_columns

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
