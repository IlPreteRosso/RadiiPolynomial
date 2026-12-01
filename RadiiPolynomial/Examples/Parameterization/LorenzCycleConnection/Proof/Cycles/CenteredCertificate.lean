import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.FourierDefect

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnedResidual

/-! A certificate for the correction equation assembled from the returned
residual, the finite and off-head columns, and the Lorenz quadratic term.
Its coefficient identities with the Lorenz equations are separate. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
noncomputable section

def correctionLinear (o : Label) : State →L[ℂ] State := ContinuousLinearMap.id ℂ _ - defect o
def correctionQuadratic (o : Label) := quadComp (fullReturn o) quadratic
def correctionEquation (o : Label) (x : State) :=
  quadMap (dataFor o).returned (correctionLinear o) (correctionQuadratic o) x

theorem corrected_quadratic_norm (o : Label) : ‖correctionQuadratic o‖ ≤ (weakC o:ℝ) := by
  have h : ‖ContinuousLinearMap.compL ℂ State Rows State (fullReturn o)‖ ≤ ‖fullReturn o‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g =>
      ContinuousLinearMap.opNorm_comp_le _ g
  apply (ContinuousLinearMap.opNorm_comp_le _ quadratic).trans
  simpa using mul_le_mul (h.trans (fullReturn_norm o)) quadratic_norm
    (ContinuousLinearMap.opNorm_nonneg quadratic) (Nat.cast_nonneg (weakC o))

set_option maxRecDepth 8192 in
theorem centered_zero (o : Label) :
    ∃ x ∈ ball (0:State) (correctionRadius o:ℝ), correctionEquation o x=0 ∧
      ∀ y ∈ closedBall (0:State) (correctionRadius o:ℝ), correctionEquation o y=0 → y=x := by
  let I := ContinuousLinearMap.id ℂ State
  let L := correctionLinear o
  let B := correctionQuadratic o
  have hZ : ‖I - I.comp L‖ ≤ (1+(nearThousand o:ℝ))/1000 := by
    simpa [I,L,correctionLinear] using defect_norm o
  have hD : ‖I.comp (L - quadDeriv L B 0)‖ ≤ 0 := by simp [quadDeriv]
  have hI : quadComp I B = B := by ext x y; rfl
  have hB : ‖quadComp I B + (quadComp I B).flip‖ ≤ 2*(weakC o:ℝ) := by
    exact (norm_quadComp_add_flip_le I B).trans (mul_le_mul_of_nonneg_left
      (by rw [hI]; exact corrected_quadratic_norm o) (by norm_num))
  obtain ⟨x,hx,he,_,hu⟩ := quadratic_radii_theorem_nondegenerate_local
    (𝕜:=ℂ) (A:=I) (A_dagger:=L) (B:=B) (L:=L) (c:=(dataFor o).returned)
    (xBar:=0) (Y₀:=(yCap o:ℝ)) (Z₀:=(1+(nearThousand o:ℝ))/1000) (Z₁:=0)
    (Z₂:=2*(weakC o:ℝ)) (r₀:=(correctionRadius o:ℝ))
    (by cases o <;> norm_num [correctionRadius])
    (by simpa [I,quadMap] using actual_displacement_norm o) hZ hD hB
    (by cases o <;> norm_num [generalRadiiPolynomial,yCap,nearThousand,weakC,correctionRadius])
    Function.injective_id
  exact ⟨x,hx,he,hu⟩

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
