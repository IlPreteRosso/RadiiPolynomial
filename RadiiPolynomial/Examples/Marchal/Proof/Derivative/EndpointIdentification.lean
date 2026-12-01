import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointDynamics
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointMarks
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRawFamily

/-! Identification of the selected endpoint by the descended contraction. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal Metric
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem exactEndpoint_return_zero :
    fibrePoint Real.pi (validatedStep (centredLift Real.pi exactEndpointFibre endpoint_marks)).val=0 := by
  let x := centredLift Real.pi exactEndpointFibre endpoint_marks
  apply slice_step_zero_of_bound_raw
  · rw [fibrePoint_centredLift]
    exact exactEndpoint_boundedRaw
  · intro j
    change partialEval Real.pi (if j.val<3 then 0 else highProject (x.val j))=0
    split_ifs
    · exact map_zero _
    · unfold highProject
      have hD (k : ℤ) : ‖(if 70<k.natAbs then 1 else 0 : ℂ)‖≤1 := by split_ifs <;> simp
      rw [partialEval_retainedDiag Real.pi _ _ _ hD]
      have hx : partialEval Real.pi (x.val j)=exactEndpointFibre j :=
        congrArg (fun y : Fibre => y j) (fibrePoint_centredLift Real.pi exactEndpointFibre endpoint_marks)
      rw [hx]
      apply ext_toRealSeq
      funext k
      rw [toRealSeq_diagCLM,toRealSeq_zero,Pi.zero_apply]
      split_ifs with hk
      · change 1*toRealSeq (exactEndpointRows j) k=0
        rw [endpoint_rows_high_zero j k hk,mul_zero]
      · rw [zero_mul]

theorem evaluated_root_is_exact_endpoint (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    fibrePoint Real.pi x.val=exactEndpointFibre := by
  let c := regeneratedCenter
  let y := fibrePoint Real.pi x.val
  let z := exactEndpointFibre
  let p := fibrePoint_marks Real.pi x
  have hY : ‖y-fibrePoint Real.pi c.val‖<1/10^6 := by
    unfold y
    rw [←fibrePoint_sub]
    apply (norm_fibrePoint_le _ _).trans_lt
    change ‖x-c‖<(1/10^6:ℝ)
    simpa only [mem_ball,dist_eq_norm] using hx
  have hZ : ‖z-fibrePoint Real.pi c.val‖<1/10^6 := by
    rw [norm_sub_rev]
    exact endpoint_fibre_distance.trans (by norm_num)
  have hY0 : fibrePoint Real.pi (validatedStep (centredLift Real.pi y p)).val=0 := by
    ext j
    have hEq (j : Fin 10) : partialEval Real.pi ((centredLift Real.pi y p).val j)=
        partialEval Real.pi (x.val j) :=
      congrArg (fun v : Fibre => v j) (fibrePoint_centredLift Real.pi y p)
    change partialEval Real.pi (stepAmbient (centredLift Real.pi y p).val j)=0
    rw [stepAmbient_fibre_congr Real.pi _ _ hEq j]
    have h := congrArg (fun v : ClosedState => v.val j) (validatedStep_of_raw_zero x hRaw)
    change stepAmbient x.val j=0 at h
    rw [h,map_zero]
  exact fibre_point_contraction Real.pi y z p endpoint_marks hY hZ hY0 exactEndpoint_return_zero

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
