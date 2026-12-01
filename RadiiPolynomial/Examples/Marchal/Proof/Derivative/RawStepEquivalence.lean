import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadCoordinateDetection

/-! Identifying the zeros of the bounded step with the actual
coefficient equations on the marked state. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem validatedStep_of_raw_zero (x : ClosedState)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    validatedStep x=0 := by
  have hHead : compress (boundedRaw x.val)=0 := by
    apply compress_zero_of_head_zero
    intro j p hp
    rw [boundedRaw_head_readback _ _ _ hp]
    exact hRaw j p
  have hComp : compress (stepAmbient x.val)=0 := by
    rw [compress_step,hHead]
    unfold archivedHeadApply
    simp
  have hMarks : stepAmbient x.val∈stateSubmodule := (validatedStep x).property
  have hZero : stepAmbient x.val=0 := by
    ext j
    apply ext_toRealSeq
    funext p
    change toRealSeq (stepAmbient x.val j) p=0
    by_cases hp : p.1.natAbs ≤ 70
    · exact compress_detects_head _ hMarks hComp j p hp
    · rw [step_tail_readback _ _ _ (by omega)]
      have h : rawResidual (fun i => x.val i)=0 := by
        funext j p
        exact hRaw j p
      rw [h]
      unfold tailReturn
      fin_cases j <;> simp [tailReorder]
  apply Subtype.ext
  exact hZero

theorem raw_zero_iff_validatedStep
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10)
    (x : ClosedState) :
    (∀ j p, rawResidual (fun i => x.val i) j p=0) ↔ validatedStep x=0 :=
  ⟨validatedStep_of_raw_zero x,step_zero_detects_raw hZ x⟩

theorem coefficientRawBranch_of_defect
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10) :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      (∀ j p, rawResidual (fun i => x.val i) j p=0) ∧
      ∀ y ∈ closedBall regeneratedCenter (1/10^6),
        (∀ j p, rawResidual (fun i => y.val i) j p=0) → y=x := by
  obtain ⟨x,hx,h0,_,hu⟩ := coefficientBranch_of_defect hZ
  exact ⟨x,hx,step_zero_detects_raw hZ x h0,fun y hy hY =>
    hu y hy (validatedStep_of_raw_zero y hY)⟩

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
