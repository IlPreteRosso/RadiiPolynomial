import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StateProjection
import RadiiPolynomial.Examples.Marchal.Proof.Center.StateY
import RadiiPolynomial.Core.Theorem

/-! Apply the installed radial theorem to the actual closed-state step.
The remaining input is the explicit centre-defect bound for this step. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000


def stateInclusion : ClosedState →L[ℂ] Ambient := stateSubmodule.subtypeL

theorem norm_inclusion_le : ‖stateInclusion‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro h
  rw [one_mul]
  exact le_rfl

def closedDerivative (x : ClosedState) : ClosedState →L[ℂ] ClosedState :=
  stateProjection.comp ((stepDerivative x.val).comp stateInclusion)

theorem closed_hasFDerivAt (x : ClosedState) :
    HasFDerivAt validatedStep (closedDerivative x) x := by
  have hInclusion (v : ClosedState) : stateInclusion v=v.val := rfl
  have hValue (v : ClosedState) : stepAmbient (stateInclusion v) =
      (validatedStep v).val := by
    rw [hInclusion]
    rfl
  have h : validatedStep = fun v => stateProjection (stepAmbient (stateInclusion v)) := by
    funext v
    rw [hValue,stateProjection_fix]
  rw [h]
  have hInner : HasFDerivAt (fun v : ClosedState => stepAmbient (stateInclusion v))
      ((stepDerivative x.val).comp stateInclusion) x :=
    (step_hasFDerivAt (stateInclusion x)).comp x (stateInclusion.hasFDerivAt (x := x))
  exact (stateProjection.hasFDerivAt (x := stepAmbient (stateInclusion x))).comp x hInner

def closedRealDerivative (x : ClosedState) : ClosedState →L[ℝ] ClosedState :=
  (closedDerivative x).restrictScalars ℝ

theorem closed_real_hasFDerivAt (x : ClosedState) :
    HasFDerivAt validatedStep (closedRealDerivative x) x :=
  (closed_hasFDerivAt x).restrictScalars ℝ

theorem closedCurvature (x y : ClosedState)
    (hx : ‖x-regeneratedCenter‖≤1/10^6) (hy : ‖y-regeneratedCenter‖≤1/10^6) :
    ‖closedDerivative x-closedDerivative y‖≤105000*‖x-y‖ := by
  have h : closedDerivative x-closedDerivative y =
      stateProjection.comp ((stepDerivative x.val-stepDerivative y.val).comp stateInclusion) := by
    ext z
    simp [closedDerivative]
  rw [h]
  have ht := stepCurvature x.val y.val hx hy
  calc
    _ ≤ ‖stateProjection‖*‖(stepDerivative x.val-stepDerivative y.val).comp stateInclusion‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*((105000*‖x-y‖)*1) := by
      have hcomp :
          ‖(stepDerivative x.val-stepDerivative y.val).comp stateInclusion‖≤
            105000*‖x-y‖*1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ht norm_inclusion_le (norm_nonneg stateInclusion) (by positivity))
      exact mul_le_mul norm_stateProjection_le hcomp
        (norm_nonneg ((stepDerivative x.val-stepDerivative y.val).comp stateInclusion)) zero_le_one
    _ = _ := by ring

theorem closedRealCurvature (x y : ClosedState)
    (hx : ‖x-regeneratedCenter‖≤1/10^6) (hy : ‖y-regeneratedCenter‖≤1/10^6) :
    ‖closedRealDerivative x-closedRealDerivative y‖≤105000*‖x-y‖ := by
  have h : closedRealDerivative x-closedRealDerivative y =
      (closedDerivative x-closedDerivative y).restrictScalars ℝ := by ext v; rfl
  rw [h,ContinuousLinearMap.norm_restrictScalars]
  exact closedCurvature x y hx hy

theorem realDefect_eq (x : ClosedState) :
    ‖ContinuousLinearMap.id ℝ ClosedState-closedRealDerivative x‖ =
      ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative x‖ := by
  rw [←ContinuousLinearMap.norm_restrictScalars
    (f := ContinuousLinearMap.id ℂ ClosedState-closedDerivative x) (𝕜' := ℝ)]
  rfl

theorem coefficientBranch_of_defect
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖≤7/10) :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      validatedStep x=0 ∧ IsUnit (closedRealDerivative x) ∧
      ∀ y ∈ closedBall regeneratedCenter (1/10^6), validatedStep y=0→y=x := by
  have hY : ‖validatedStep regeneratedCenter‖ ≤ 1/10^8 := by
    rw [validatedStep_center]
    exact literal_Y_state.le
  have hZ' : ‖ContinuousLinearMap.id ℝ ClosedState-closedRealDerivative regeneratedCenter‖≤7/10 := by
    rwa [realDefect_eq]
  have hvar (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6)) :
      ‖closedRealDerivative x-closedRealDerivative regeneratedCenter‖ ≤
        105000*‖x-regeneratedCenter‖ := by
    apply closedRealCurvature
    · exact (by simpa only [mem_ball,dist_eq_norm] using hx : ‖x-regeneratedCenter‖<1/10^6).le
    · norm_num
  obtain ⟨x,hx,hzero,hu,hunique⟩ :=
    exists_zero_of_radial_derivative (G := validatedStep) (DG := closedRealDerivative)
      (c := regeneratedCenter) (r := 1/10^6) (K := 105000)
      (by norm_num) (by norm_num)
      (fun x _ => (closed_real_hasFDerivAt x).hasFDerivWithinAt)
      hY hZ' hvar (by norm_num) (by norm_num)
  exact ⟨x,hx,hzero,hu,fun y hy hz =>
    hunique y hy (closed_real_hasFDerivAt y).continuousAt.continuousWithinAt hz⟩

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
