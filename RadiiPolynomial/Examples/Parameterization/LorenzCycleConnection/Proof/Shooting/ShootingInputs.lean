import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowEndpoint

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ReferenceCharts

/-! The normalized shooting ball is exactly contained in the input
boxes used for the numerical trajectory and chart evaluations. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem center_node_eq (j : Fin 160) : node normalCenter j=nodeCenter j := by
  funext i
  have hi : (position j i).val<480 := by change 3*j.val+i.val<480; omega
  rw [node,physical_center,nodeCenter,nodeQ,physicalCenterQ,ite_eq_left hi]

theorem center_time_eq : flightStep normalCenter=(centerTimeQ:ℝ) := by
  rw [flightStep,physical_center,centerTimeQ,Rat.cast_div]
  norm_num

theorem center_certifiedState (j : Fin 160) :
    certifiedState (j:=j) (wide:=false) (node normalCenter j) (flightStep normalCenter) := by
  rw [center_node_eq,center_time_eq]
  exact ⟨QInterval.point_contains _,fun i => QInterval.point_contains _⟩

theorem duration_deviation {u : Coordinates} (hu : u∈closedBall normalCenter shootingRadius) :
    |flightStep u - (centerTimeQ:ℝ)| ≤ ((1/10000000:ℚ)/160:ℚ) := by
  have he := normalized_error_of_closedBall hu duration
  have hw : (rowWeight duration:ℝ)=1/100 := by norm_num [rowWeight,duration]
  have he' : |physicalCoordinates u duration-(physicalCenterQ duration:ℝ)| ≤ 1/10000000 := by
    rw [hw] at he
    norm_num [shootingRadius] at he ⊢
    exact he
  rw [flightStep,centerTimeQ,Rat.cast_div]
  norm_num only [Rat.cast_ofNat,Rat.cast_one,Rat.cast_div]
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤160)]
  have hle := div_le_div_of_nonneg_right he' (show (0:ℝ)≤160 by norm_num)
  exact hle.trans (by norm_num)

theorem ball_time_box {u : Coordinates} (hu : u∈closedBall normalCenter shootingRadius) :
    (timeBox true).Contains (flightStep u) :=
  QInterval.around_contains _ _ (duration_deviation hu)

theorem node_certifiedState {u : Coordinates} (hu : u∈closedBall normalCenter shootingRadius)
    (j : Fin 160) : certifiedState (j:=j) (wide:=true) (node u j) (flightStep u) := by
  refine ⟨ball_time_box hu,fun i => ?_⟩
  have hi := local_node_mem hu j
  rw [mem_closedBall,dist_eq_norm] at hi
  have he := (norm_le_pi_norm (node u j-nodeCenter j) i).trans hi
  apply QInterval.around_contains
  simpa only [nodeCenter,Pi.sub_apply,Real.norm_eq_abs] using he

theorem phase_coordinates_box {u : Coordinates} (hu : u∈closedBall normalCenter shootingRadius)
    (side : Boundary) : (phaseBox side true).Contains (physicalCoordinates u (phaseIndex side)) := by
  have he := normalized_error_of_closedBall hu (phaseIndex side)
  have hw : (rowWeight (phaseIndex side):ℝ)=1/100 := by
    fin_cases side <;> norm_num [phaseIndex,rowWeight,unstablePhase,stablePhase]
  apply QInterval.around_contains
  rw [hw] at he
  norm_num [phaseCenterQ,shootingRadius] at he ⊢
  exact he

theorem center_mem_box : normalCenter ∈ closedBall normalCenter shootingRadius :=
  mem_closedBall_self (by norm_num [shootingRadius])

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
