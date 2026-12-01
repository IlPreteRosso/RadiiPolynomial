import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellOperator
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.BlockNorm

noncomputable section
open ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

/-- Transfer an endomorphism with the real-even Plancherel isometry. -/
def spectralAction (R : GraphState →L[ℝ] GraphState) : GraphState →L[ℝ] GraphState :=
  realPlancherel.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp realPlancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The reverse transfer to the physical (L^2) line is isometric too. -/
def physicalAction (R : GraphState →L[ℝ] GraphState) : GraphState →L[ℝ] GraphState :=
  realPlancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp realPlancherel.toContinuousLinearEquiv.toContinuousLinearMap)

theorem spectralAction_norm (R : GraphState →L[ℝ] GraphState) : ‖spectralAction R‖ = ‖R‖ := by
  apply le_antisymm
  · apply (spectralAction R).opNorm_le_bound R.opNorm_nonneg
    intro x
    change ‖realPlancherel (R (realPlancherel.symm x))‖ ≤ _
    rw [realPlancherel.norm_map, ← realPlancherel.symm.norm_map x]
    exact R.le_opNorm _
  · apply R.opNorm_le_bound (spectralAction R).opNorm_nonneg
    intro x
    have h := (spectralAction R).le_opNorm (realPlancherel x)
    change ‖realPlancherel (R (realPlancherel.symm (realPlancherel x)))‖ ≤ _ at h
    rwa [realPlancherel.symm_apply_apply, realPlancherel.norm_map, realPlancherel.norm_map] at h

/-- Exact operator behind the derivative comparison. In physical coordinates
the transformed nonlinear derivative is multiplied by the constant graph sign.
The leading linear part becomes the identity since the sign squares to one. -/
def physicalNonlinear (s : ℝ) (N : GraphBilinear) (u : GraphState) :
    GraphState →L[ℝ] GraphState := s • physicalAction (N u + N.flip u)

theorem signed_defect_eq (s : ℝ) (hs : s*s = 1) (B : GraphState →L[ℝ] GraphState)
    (N : GraphBilinear) (u : GraphState) :
    ContinuousLinearMap.id ℝ GraphState -
      (s • spectralAction B).comp (residualDerivative s N u) =
    spectralAction (ContinuousLinearMap.id ℝ GraphState -
      B.comp (ContinuousLinearMap.id ℝ GraphState + physicalNonlinear s N u)) := by
  ext1 x
  let J := realPlancherel
  change x - s • J (B (J.symm (s • x + (N u + N.flip u) x))) =
    J (J.symm x - B (J.symm x + s • J.symm ((N u + N.flip u) (J (J.symm x)))))
  rw [J.apply_symm_apply, map_add, map_smul]
  rw [map_sub, J.apply_symm_apply, sub_right_inj]
  simp only [map_add, map_smul, smul_add, smul_smul, hs, one_smul]

/-- The comparison bound isolates the sole localization input: the norm
distance between the actual physical-line and period-cell nonlinear terms. -/
theorem localized_derivative_bound (s : ℝ) (hs : s*s = 1)
    (B Q : GraphState →L[ℝ] GraphState)
    (N : GraphBilinear) (u : GraphState) :
    ‖ContinuousLinearMap.id ℝ GraphState -
      (s • spectralAction B).comp (residualDerivative s N u)‖ ≤
    ‖ContinuousLinearMap.id ℝ GraphState - B.comp (ContinuousLinearMap.id ℝ GraphState+Q)‖
      + ‖B‖ * ‖physicalNonlinear s N u - Q‖ := by
  rw [signed_defect_eq s hs B N u, spectralAction_norm]
  have h : ContinuousLinearMap.id ℝ GraphState -
      B.comp (ContinuousLinearMap.id ℝ GraphState + physicalNonlinear s N u) =
      (ContinuousLinearMap.id ℝ GraphState - B.comp (ContinuousLinearMap.id ℝ GraphState+Q)) -
        B.comp (physicalNonlinear s N u-Q) := by
    rw [comp_sub, comp_add, comp_add]
    abel
  rw [h]
  let A₀ := ContinuousLinearMap.id ℝ GraphState - B.comp (ContinuousLinearMap.id ℝ GraphState+Q)
  let A₁ := B.comp (physicalNonlinear s N u-Q)
  have htriangle : ‖A₀ - A₁‖ ≤ ‖A₀‖ + ‖A₁‖ := by
    apply (A₀ - A₁).opNorm_le_bound (add_nonneg A₀.opNorm_nonneg A₁.opNorm_nonneg)
    intro x
    change ‖A₀ x - A₁ x‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (A₀.le_opNorm x) (A₁.le_opNorm x))
  exact htriangle.trans (add_le_add_right (opNorm_comp_le B (physicalNonlinear s N u-Q)) _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
