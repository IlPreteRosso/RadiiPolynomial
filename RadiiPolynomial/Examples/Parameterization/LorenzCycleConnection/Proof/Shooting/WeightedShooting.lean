import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingData

/-! The frozen normalized box, exact linear return, and contraction
principle. The signed arithmetic and interval producers are separate. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric
open scoped NNReal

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

private theorem normalizedPreconditioner_injective :
    Function.Injective normalizedPreconditioner := by
  intro u v huv
  apply archivedPreconditioner_injective
  funext i
  have hi := congrFun huv i
  simpa only [normalizedPreconditioner, ContinuousLinearMap.comp_apply, rowNormalization_apply,
    div_left_inj' (rowWeight_pos i).ne'] using hi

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

private theorem step_eq_self_iff (F : Coordinates → Coordinates) (u : Coordinates) :
    step F u = u ↔ F u = 0 :=
  RadiiPolynomial.fixedPoint_injective_iff_zero normalizedPreconditioner_injective u

private theorem displacement (F : Coordinates → Coordinates) :
    ‖step F normalCenter-normalCenter‖ = ‖returnResidual F normalCenter‖ := by
  rw [step_apply,show normalCenter-returnResidual F normalCenter-normalCenter =
    -(returnResidual F normalCenter) by abel,norm_neg]

/-- The fixed-point theorem in the actual normalized shooting coordinates.
The signed secant estimates can be supplied directly, without a
differentiability premise for the local flow with respect to initial data. -/
theorem root_of_return_bounds (F : Coordinates → Coordinates)
    (hY : ‖returnResidual F normalCenter‖ ≤ 3/500000)
    (hQ : ∀ x ∈ closedBall normalCenter shootingRadius,
      ∀ y ∈ closedBall normalCenter shootingRadius,
      ‖step F x-step F y‖ ≤ (1/5:ℝ)*‖x-y‖) :
    ∃ u ∈ ball normalCenter shootingRadius, F u=0 := by
  let C := closedBall normalCenter shootingRadius
  have hc : normalCenter ∈ C := mem_closedBall_self (by norm_num [shootingRadius])
  have hstep (x : Coordinates) (hx : x ∈ C) :
      ‖step F x-normalCenter‖ < shootingRadius := by
    have hr : ‖x-normalCenter‖ ≤ shootingRadius := by
      simpa [C,mem_closedBall,dist_eq_norm] using hx
    calc
      _ ≤ ‖step F x-step F normalCenter‖ + ‖step F normalCenter-normalCenter‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1/5:ℝ)*shootingRadius+3/500000 := add_le_add
        ((hQ x hx normalCenter hc).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
        ((displacement F).trans_le hY)
      _ < _ := by norm_num [shootingRadius]
  have hmaps : MapsTo (step F) C C := by
    intro x hx
    exact mem_closedBall.mpr (by simpa only [dist_eq_norm] using (hstep x hx).le)
  have hK : ContractingWith (1/5 : ℝ≥0) (hmaps.restrict (step F) C C) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (step F (x : Coordinates)) (step F (y : Coordinates)) ≤
        ((1/5 : ℝ≥0) : ℝ) * dist (x : Coordinates) (y : Coordinates)
      simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        using hQ _ x.2 _ y.2
  have hComplete : IsComplete C := isClosed_closedBall.isComplete
  obtain ⟨u, hu, hfix, _⟩ := hK.exists_fixedPoint' hComplete hmaps hc
    (edist_ne_top normalCenter (step F normalCenter))
  refine ⟨u, mem_ball.mpr ?_, (step_eq_self_iff F u).mp hfix.eq⟩
  have hb := hstep u hu
  rwa [hfix.eq] at hb

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
