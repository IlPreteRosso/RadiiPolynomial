import RadiiPolynomial.Core.FiniteSecant
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingData

/-! The frozen normalized box, exact linear return, and contraction
principle. The signed arithmetic and interval producers are separate. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem normalized_error_of_closedBall {u : Coordinates}
    (hu : u ∈ closedBall normalCenter shootingRadius) (i : Index) :
    |physicalCoordinates u i - (physicalCenterQ i:ℝ)| ≤ (rowWeight i:ℝ)*shootingRadius := by
  rw [mem_closedBall,dist_eq_norm] at hu
  rw [←physical_center i, physicalCoordinates, physicalCoordinates,
    ←mul_sub,abs_mul,abs_of_pos (rowWeight_pos i)]
  apply mul_le_mul_of_nonneg_left _ (rowWeight_pos i).le
  have hi : |u i-normalCenter i| ≤ ‖u-normalCenter‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (u-normalCenter) i
  exact hi.trans hu

def returnResidual (F : Coordinates → Coordinates) (u : Coordinates) : Coordinates :=
  fun i => archivedPreconditioner (F u) i / (rowWeight i:ℝ)

private def rowNormalization : Coordinates →L[ℝ] Coordinates :=
  ContinuousLinearMap.pi fun i =>
    (rowWeight i : ℝ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index => ℝ) i

private theorem rowNormalization_apply (u : Coordinates) (i : Index) :
    rowNormalization u i = u i / (rowWeight i : ℝ) := by
  simp [rowNormalization, div_eq_mul_inv, mul_comm]

private def normalizedPreconditioner : Coordinates →L[ℝ] Coordinates :=
  rowNormalization.comp archivedPreconditioner

private theorem returnResidual_eq_preconditioner (F : Coordinates → Coordinates) (u : Coordinates) :
    returnResidual F u = normalizedPreconditioner (F u) := by
  funext i
  simp only [returnResidual, normalizedPreconditioner, ContinuousLinearMap.comp_apply,
    rowNormalization_apply]

def step (F : Coordinates → Coordinates) (u : Coordinates) : Coordinates :=
  RadiiPolynomial.NewtonLikeMap normalizedPreconditioner F u

theorem step_apply (F : Coordinates → Coordinates) (u : Coordinates) :
    step F u = u - returnResidual F u := by
  rw [step, RadiiPolynomial.NewtonLikeMap, returnResidual_eq_preconditioner]

/-- The fixed-point theorem in the actual normalized shooting coordinates.
The signed secant estimates can be supplied directly, without a
differentiability premise for the local flow with respect to initial data. -/
theorem root_of_return_bounds (F : Coordinates → Coordinates)
    (hY : ‖returnResidual F normalCenter‖ ≤ 3/500000)
    (hQ : ∀ x ∈ closedBall normalCenter shootingRadius,
      ∀ y ∈ closedBall normalCenter shootingRadius,
      ‖step F x-step F y‖ ≤ (1/5:ℝ)*‖x-y‖) :
    ∃ u ∈ ball normalCenter shootingRadius, F u=0 := by
  have hmargin : ‖normalizedPreconditioner.toLinearMap (F normalCenter)‖ ≤ 3/500000 := by
    rwa [ContinuousLinearMap.coe_coe, ← returnResidual_eq_preconditioner]
  refine (RadiiPolynomial.exists_zero_of_return_secants (c := normalCenter) (r := shootingRadius)
    normalizedPreconditioner.toLinearMap F (q := 1/5) (by norm_num) ?_
    (by simpa only [step, NewtonLikeMap, ContinuousLinearMap.coe_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hQ)).imp
    fun _ => And.imp_right And.left
  generalize ‖normalizedPreconditioner.toLinearMap (F normalCenter)‖ = a at hmargin ⊢
  norm_num [shootingRadius] at hmargin ⊢
  linarith

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
