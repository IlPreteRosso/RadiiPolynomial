import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.FibreRaw

/-! Raw zeros in one parameter fibre are zeros of the actual archived
return at that parameter, including the infinite Fourier tail. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open scoped Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
private theorem fibre_head_readback (θ : ℝ) (x : Ambient) (j : Fin 10) (k : ℤ)
    (hk : k.natAbs ≤ 70) :
    toRealSeq (partialEval θ (boundedRaw x j)) k =
      fibreRaw θ (fibrePoint θ x) j k := by
  rw [partialEval_coefficient,←parameterRawRow_eval]
  congr 1
  apply ext_toRealSeq
  funext n
  rw [selectTime_coeff,parameterRawRow_coeff,boundedRaw_head_readback x j (k,n) hk]

theorem fibre_tail_readback (θ : ℝ) (x : Ambient) (j : Fin 10) (k : ℤ)
    (hk : 70 < k.natAbs) :
    toRealSeq (partialEval θ (stepAmbient x j)) k =
      tailSymbol k * tailReorder (fun i => fibreRaw θ (fibrePoint θ x) i k) j := by
  have h : selectTime k (stepAmbient x j) =
      tailSymbol k • tailReorder (fun i => parameterRawRow x i k) j := by
    apply ext_toRealSeq
    funext n
    rw [selectTime_coeff,step_tail_readback x j (k,n) hk,toRealSeq_smul,Pi.smul_apply,smul_eq_mul]
    fin_cases j <;>
      simp [tailReturn,tailReorder,parameterRawRow_coeff,toRealSeq_zero]
  rw [partialEval_coefficient,h,map_smul,smul_eq_mul]
  fin_cases j <;> simp [tailReorder,parameterRawRow_eval]

theorem slice_step_zero_of_raw (θ : ℝ) (x : ClosedState)
    (hRaw : ∀ j k, fibreRaw θ (fibrePoint θ x.val) j k=0) :
    fibrePoint θ (validatedStep x).val=0 := by
  let z := insertFibre (fibrePoint θ (boundedRaw x.val))
  have hz (j : Fin 10) : partialEval θ (boundedRaw x.val j)=partialEval θ (z j) :=
    (congrArg (fun y : Fibre => y j) (fibrePoint_insert θ (fibrePoint θ (boundedRaw x.val)))).symm
  have hCompress : compress z=0 := by
    apply compress_zero_of_head_zero
    intro j p hp
    rcases p with ⟨k,n⟩
    have hs := (fibre_head_readback θ x.val j k hp).trans (hRaw j k)
    change toRealSeq (embFst timeWeight parameterWeight
      (partialEval θ (boundedRaw x.val j))) (k,n)=0
    rw [toRealSeq_embFst timeWeight parameterWeight,hs]
    split_ifs <;> rfl
  have hExpand (j : Fin 10) :
      partialEval θ (expand (archivedHeadApply (compress (boundedRaw x.val))) j)=0 := by
    rw [expand_fibre_congr θ _ _
      (archivedHead_fibre_congr θ _ _ (compress_fibre_congr θ _ _ hz)) j,hCompress]
    have hHead : archivedHeadApply (0 : Head)=0 := by
      unfold archivedHeadApply
      simp
    rw [hHead,map_zero]
    exact map_zero (partialEval θ)
  have hReturn (v : Ambient) :
      sourceReturn v=expand (archivedHeadApply (compress v))+actualTail v := by
    simpa only [archivedHeadApply,archivedHeadLinear,Matrix.mulVecLin_apply] using
      sourceReturn_readback v
  ext j
  change partialEval θ (stepAmbient x.val j)=0
  apply ext_toRealSeq
  funext k
  rw [toRealSeq_zero,Pi.zero_apply]
  by_cases hk : 70 < k.natAbs
  · rw [fibre_tail_readback θ x.val j k hk]
    fin_cases j <;> simp [tailReorder,hRaw]
  · rw [stepAmbient,hReturn]
    change toRealSeq (partialEval θ (highInput x.val j+
      (expand (archivedHeadApply (compress (boundedRaw x.val))) j+
        actualTail (boundedRaw x.val) j))) k=0
    rw [map_add,map_add,hExpand,zero_add,toRealSeq_add,Pi.add_apply]
    have hHigh : toRealSeq (partialEval θ (highInput x.val j)) k=0 := by
      rw [partialEval_coefficient]
      suffices hs : selectTime k (highInput x.val j)=0 by rw [hs,map_zero]
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply]
      change toRealSeq (if j.val<3 then 0 else highProject (x.val j)) (k,n)=0
      split_ifs <;> simp [highProject,toRealSeq_diagCLM,toRealSeq_zero,hk]
    have hTail : toRealSeq (partialEval θ (actualTail (boundedRaw x.val) j)) k=0 := by
      rw [partialEval_coefficient]
      suffices hs : selectTime k (actualTail (boundedRaw x.val) j)=0 by rw [hs,map_zero]
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply,actualTail_at]
      split_ifs <;> simp [tailDiag,tailSymbol,toRealSeq_diagCLM,toRealSeq_zero,hk]
    rw [hHigh,hTail,zero_add]

theorem fibre_raw_zero_return (θ : ℝ) (y : Fibre) (hy : hasFibreMarks y)
    (hraw : ∀ j k, fibreRaw θ y j k=0) :
    fibrePoint θ (validatedStep (centredLift θ y hy)).val=0 := by
  apply slice_step_zero_of_raw
  simpa only [fibrePoint_centredLift] using hraw

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
