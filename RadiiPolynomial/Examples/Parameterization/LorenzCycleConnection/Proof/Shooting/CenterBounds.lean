import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.BudgetSound

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ShootingInputs

/-! The center residual of the actual flow and supplied true traces
inherits the signed finite displacement bound. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem enclosed_chart_center (side : Boundary) {P dP : ℝ→Spatial}
    (hP : TraceControl side P dP) (i : Fin 3) :
    (chartEndpointBox side i).Contains (P (physicalCoordinates normalCenter (phaseIndex side)) i) := by
  let t := physicalCoordinates normalCenter (phaseIndex side)
  have ht : t=(phaseCenterQ side:ℝ) := physical_center _
  have H := finiteTraceBox_contains side (wide:=false) (t:=t)
    (by rw [ht]; exact QInterval.point_contains _) i
  have h := hP.value_error t (phase_coordinates_box center_mem_box side)
  have h' := (norm_le_pi_norm (P t-finiteTrace side t) i).trans h
  exact rounded_contains (guardInterval_contains H
    (by simpa only [Pi.sub_apply,Real.norm_eq_abs,chartValueAllowance] using h'))

theorem enclosed_state_center (j : Fin 160) (i : Fin 3) :
    (stateEndpointBox j false i).Contains (image normalCenter j i) := by
  have ht := valid_step center_mem_box
  have H := state_endpoint_error_and_value j (local_node_mem center_mem_box j)
    ht.1.le ht.2 (center_certifiedState j) i
  apply rounded_contains
  apply guardInterval_contains H.1
  rw [show (stateRoundoff:ℝ)=1/10^15 by norm_num [stateRoundoff]]
  exact H.2

theorem listTable_lookup {α : Type*} [Inhabited α] {n : ℕ}
    (f : Fin n→α) (k : Fin n) :
    (Array.ofFn f)[k.val]! = f k := by
  have hk : k.val<(Array.ofFn f).size := by simpa only [Array.size_ofFn] using k.isLt
  rw [getElem!_pos (Array.ofFn f) k.val hk]
  exact Array.getElem_ofFn hk

private theorem centerValues_at (k : Index) : centerValues[k.val]! = centerRowBox k :=
  listTable_lookup centerRowBox k

theorem center_shooting_rows {P E Q F : ℝ→Spatial}
    (hP : TraceControl 0 P E) (hQ : TraceControl 1 Q F) (k : Index) :
    (centerValues[k.val]!).Contains (shooting P Q normalCenter k) := by
  rw [centerValues_at]
  let j := rowBlock k
  let i := rowComponent k
  have hφ₁ : phaseIndex 0 = unstablePhase := rfl
  have hφ₂ : phaseIndex 1 = stablePhase := rfl
  let n : Fin 160 := ⟨j.val-1,by omega⟩
  change QInterval.Contains
    (if j.val=0 then QInterval.sub (QInterval.point (nodeQ 0 i)) (chartEndpointBox 0 i)
     else if hj : j.val<160 then
       QInterval.sub (QInterval.point (nodeQ ⟨j.val,hj⟩ i)) (stateEndpointBox n false i)
     else QInterval.sub (stateEndpointBox n false i) (chartEndpointBox 1 i))
    (rawRow P Q normalCenter j i)
  rw [rawRow]
  by_cases hz : j.val=0
  · simp only [ite_eq_left hz]
    rw [center_node_eq]
    exact QInterval.sub_contains (QInterval.point_contains _) (by
      simpa only [hφ₁] using enclosed_chart_center 0 hP i)
  · simp only [ite_eq_right hz]
    by_cases hj : j.val<160
    · simp only [dite_eq_left hj]
      rw [center_node_eq]
      exact QInterval.sub_contains (QInterval.point_contains _) (enclosed_state_center n i)
    · simp only [dite_eq_right hj]
      exact QInterval.sub_contains (enclosed_state_center n i) (by
        simpa only [hφ₂] using enclosed_chart_center 1 hQ i)

theorem actual_shooting_Y {P E Q F : ℝ→Spatial}
    (hP : TraceControl 0 P E) (hQ : TraceControl 1 Q F) :
    ‖returnResidual (shooting P Q) normalCenter‖ ≤ 3/500000 :=
  Y_bound_of_center_enclosures (shooting P Q) (center_shooting_rows hP hQ)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
