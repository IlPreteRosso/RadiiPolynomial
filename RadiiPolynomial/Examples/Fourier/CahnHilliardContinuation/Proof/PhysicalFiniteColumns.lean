import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.HeadDetector
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FiniteDefectAdapter

/-! Numerical contract of the regenerated continuation example.
The remaining certificate input is the finite collection of snapped
signed column norms. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Set

set_option maxRecDepth 4096 in
theorem physical_of_finite_snapped_columns
    (hZ : ∀ j ≤ 60, ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j)‖ ≤
      0.3 * columnWeight j) :
    ∃ u : CosineCoefficients, ‖(u:Family)-approximation‖ < radius ∧
      ∀ p ∈ region, ∃ s ∈ square, pinchedSource s=p ∧ SteadyMode p (slice s (u:Family)) ∧
      |(∫ y in (0:ℝ)..1, profile (slice s (u:Family)) y) -
        (∫ y in (0:ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693 := by
  have hDef := decodedDefect_of_snappedFinite actualCosineDG hZ
  have hinj := normalized_injective_of_defect hDef
  have hInjective : Set.InjOn normalizedPreconditioner {w | CosineFamily w} := by
    intro x hx y hy hxy
    change CosineFamily x at hx
    change CosineFamily y at hy
    let x' : CosineCoefficients := ⟨x,cosine_mem hx⟩
    let y' : CosineCoefficients := ⟨y,cosine_mem hy⟩
    have he : cosineNormalizedPreconditioner x' = cosineNormalizedPreconditioner y' :=
      Subtype.ext hxy
    exact congrArg Subtype.val (hinj he)
  exact regenerated_physical_with_exact_Y
    (fun v => cosine_mem (preconditionedG_cosine (cosine_state v)))
    actualCosineDG (fun v => chartResidual_cosine (cosine_state v)) hInjective hDef

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
