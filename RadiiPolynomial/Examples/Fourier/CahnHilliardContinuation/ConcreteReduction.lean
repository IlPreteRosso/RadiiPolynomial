import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ModeReturn
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Curvature
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.NormalizedResidual
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The radial reduction specialized to the concrete decoded cubic.
The finite defect, preservation of the cosine subspace, and injectivity
on the normalized residual image are explicit obligations. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial Metric Set

private def restrictG
    (hg : ∀ u : CosineCoefficients, preconditionedG (u : Family) ∈ cosineSubspace)
    (u : CosineCoefficients) : CosineCoefficients :=
  ⟨preconditionedG (u : Family), hg u⟩

def restrictDG
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (u : CosineCoefficients) : CosineCoefficients →L[ℝ] CosineCoefficients :=
  (((preconditionedDG (u : Family)).restrictScalars ℝ).comp cosineSubspace.subtypeL).codRestrict
    cosineSubspace (hdg u)

set_option maxRecDepth 1024 in
private theorem hasFDerivAt_restrictG
    (hg : ∀ u : CosineCoefficients, preconditionedG (u : Family) ∈ cosineSubspace)
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (u : CosineCoefficients) :
    HasFDerivAt (restrictG hg) (restrictDG hdg u) u := by
  let j := cosineSubspace.subtypeL
  have h := ((hasFDerivAt_preconditionedG (u : Family)).restrictScalars ℝ).comp u j.hasFDerivAt
  have he : j.comp (restrictDG hdg u) =
      ((preconditionedDG (u : Family)).restrictScalars ℝ).comp j := by
    ext v
    rfl
  have hh : HasFDerivAt (preconditionedG ∘ j) (j.comp (restrictDG hdg u)) u := by
    rw [he]
    exact h
  have hcont : ContinuousAt (restrictG hg) u :=
    (cosineSubspace.isEmbedding_subtypeL.isInducing.continuousAt_iff).2 h.continuousAt
  exact HasFDerivAt.of_comp_of_isEmbedding hcont j.hasFDerivAt
    cosineSubspace.isEmbedding_subtypeL hh (Filter.EventuallyEq.rfl)

set_option maxRecDepth 1024 in
private theorem restrictDG_variation
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (u : CosineCoefficients) (hu : u ∈ ball cosineCenter radius) :
    ‖restrictDG hdg u - restrictDG hdg cosineCenter‖ ≤ 2400 * ‖u-cosineCenter‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(preconditionedDG (u : Family) - preconditionedDG approximation) (v : Family)‖ ≤ _
  have hnorm : ‖(u : Family) - approximation‖ ≤ 0.0000411693 := by
    change ‖u-cosineCenter‖ ≤ radius
    exact (show ‖u-cosineCenter‖ < radius by simpa only [mem_ball, dist_eq_norm] using hu).le
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (regenerated_curvature _ hnorm) (norm_nonneg _))

set_option maxRecDepth 1024 in
theorem regenerated_physical_enclosure
    (hg : ∀ u : CosineCoefficients, preconditionedG (u : Family) ∈ cosineSubspace)
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (hres : ∀ u : CosineCoefficients, CosineFamily (chartResidual (u : Family)))
    (hdet : Set.InjOn normalizedPreconditioner {w | CosineFamily w})
    (hY : ‖preconditionedG approximation‖ ≤ displacementBound)
    (hZ : ‖ContinuousLinearMap.id ℝ CosineCoefficients - restrictDG hdg cosineCenter‖ ≤
      derivativeDefectBound) :
    ∃ u : CosineCoefficients, ‖(u : Family)-approximation‖ < radius ∧
      ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧ SteadyMode p (slice s (u : Family)) ∧
      |(∫ y in (0 : ℝ)..1, profile (slice s (u : Family)) y) -
        (∫ y in (0 : ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693 := by
  have hY' : ‖restrictG hg cosineCenter‖ ≤ displacementBound := hY
  obtain ⟨u, hu, hzero, _⟩ := RadiiPolynomial.exists_zero_of_radial_derivative
    (G := restrictG hg) (DG := restrictDG hdg) (c := cosineCenter) (r := radius) (K := 2400)
    (by norm_num [radius]) (by norm_num)
    (fun v _ => (hasFDerivAt_restrictG hg hdg v).hasFDerivWithinAt)
    hY' hZ (restrictDG_variation hdg)
    (by norm_num [displacementBound, derivativeDefectBound, radius])
    (by norm_num [derivativeDefectBound, radius])
  have hz : preconditionedG (u : Family) = 0 := congrArg Subtype.val hzero
  have hu' : ‖(u : Family) - approximation‖ < radius := by
    change ‖u-cosineCenter‖ < radius
    simpa only [mem_ball, dist_eq_norm] using hu
  exact ⟨u, hu', physical_enclosure_of_family_zero _ (cosine_state u)
    (steady_of_preconditioned_zero hdet _ (hres u) hz) hu'.le⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
