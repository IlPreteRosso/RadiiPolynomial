import RadiiPolynomial.Examples.Marchal.Proof.Center.FamilyActions
import RadiiPolynomial.Examples.Marchal.Proof.Center.TailReturnSymmetry
import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralRows

/-! The actual literal centre residual and the return inhabit the
closed coefficient state with its original weighted norm. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def parityMark (j : Fin 10) : ℂ := if j=5∨j=8 then -1 else 1

theorem halfSign_of_allowed (j : Fin 10) (k : ℤ) (h : allowedMode j k) :
    halfSign k=parityMark j := by
  unfold allowedMode at h
  unfold halfSign parityMark
  split_ifs at h with h₀ h₁
  · have hj : ¬(j=5∨j=8) := by rintro (rfl|rfl) <;> norm_num at h₀
    simp [h,hj]
  · have hn : k%2≠0 := by omega
    simp [h₁,hn]
  · simp [h,h₁]

private theorem centreParam (j : Fin 10) : reflectParameter (regenerated j)=regenerated j :=
  (reflectParameter_fix _).mpr (((mem_iff_marks _).mp regenerated_mem).1 j)

private theorem centreHalf (j : Fin 10) : halfShift (regenerated j) =
    parityMark j • regenerated j := by
  apply ext_toRealSeq
  funext p
  rw [halfShift_coeff,toRealSeq_smul]
  change halfSign p.1 * _ = parityMark j * _
  by_cases h : allowedMode j p.1
  · rw [halfSign_of_allowed j p.1 h]
  · have hz : toRealSeq (regenerated j) p=0 :=
      ((mem_iff_marks _).mp regenerated_mem).2.2 j p.1 p.2 h
    rw [hz,mul_zero,mul_zero]

private theorem centreTime (j : Fin 10) (h : j≠9) :
    timeReflect (regenerated j)=reflectionSign j • regenerated j := by
  apply ext_toRealSeq
  funext p
  rw [timeReflect_coeff,toRealSeq_smul]
  exact ((mem_iff_marks _).mp regenerated_mem).2.1 j p.1 p.2 h

private theorem omegaParam :
    reflectParameter RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  simp only [map_smul,map_sub,map_add,map_one,reflectParameter,autMap_single]
  change (1/2:ℂ) • (1:Family) - (1/4:ℂ) • (single (0,-1) 1+single (0,1) 1) =
    (1/2:ℂ) • (1:Family) - (1/4:ℂ) • (single (0,1) 1+single (0,-1) 1)
  rw [add_comm (single (0,-1) (1:ℂ) : Family)]

private theorem omegaHalf : halfShift RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  simp only [map_smul,map_sub,map_add,map_one,halfShift,liftAlgHom_single]
  rfl

private theorem omegaTime : timeReflect RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  simp only [map_smul,map_sub,map_add,map_one,timeReflect,autMap_single]
  rfl

private theorem paramDelta (s : ℤ) (f : Family) :
    reflectParameter (exactDelta s f)=exactDelta s (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem paramDeriv (f : Family) :
    reflectParameter (finiteDeriv f)=finiteDeriv (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem paramMean (f : Family) :
    reflectParameter (timeMean f)=timeMean (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem halfDelta (s : ℤ) (f : Family) :
    halfShift (exactDelta s f)=exactDelta s (halfShift f) := halfShift_diag _ _ _ f

private theorem halfDeriv (f : Family) :
    halfShift (finiteDeriv f)=finiteDeriv (halfShift f) := halfShift_diag _ _ _ f

private theorem halfObservation (f : Family) : halfShift (atTimeZero f)=atTimeZero f :=
  (fixed_embed (timeZero f)).2
private theorem timeObservation (f : Family) : timeReflect (atTimeZero f)=atTimeZero f :=
  (fixed_embed (timeZero f)).1

private theorem timeDelta1 (f : Family) :
    timeReflect (exactDelta 1 f)=exactDelta 2 (timeReflect f) := (timeReflect_exactDelta f).1
private theorem timeDelta2 (f : Family) :
    timeReflect (exactDelta 2 f)=exactDelta 1 (timeReflect f) := (timeReflect_exactDelta f).2

set_option linter.unusedSimpArgs false in
private theorem residualParam (j : Fin 10) :
    reflectParameter (markedRows exactDelta j)=markedRows exactDelta j := by
  fin_cases j <;>
    simp only [markedRows,Matrix.cons_val_zero',Matrix.cons_val_succ',
      firstM_value,meanM_value,gammaM_value,← exactDelta_one,
      map_mul,map_add,map_sub,map_pow,map_neg,map_one,reflectParameter_atTimeZero,
      paramDelta,paramDeriv,paramMean,reflectParameter_timeReflect,centreParam,omegaParam]

private theorem residualHalf (j : Fin 10) :
    halfShift (markedRows exactDelta j)=parityMark j • markedRows exactDelta j := by
  fin_cases j <;>
    norm_num [markedRows,Matrix.cons_val_zero',firstM_value,meanM_value,gammaM_value,
      halfObservation,halfShift_timeMean,halfDelta,halfDeriv,halfShift_timeReflect,
      centreHalf,omegaHalf,parityMark]
  all_goals ring

private theorem residualTime (j : Fin 10) (hj : j≠9) :
    timeReflect (markedRows exactDelta j)=reflectionSign j • markedRows exactDelta j := by
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals
    norm_num [markedRows,Matrix.cons_val_zero',firstM_value,meanM_value,gammaM_value,
      timeObservation,timeReflect_timeMean,timeReflect_sq,timeDelta1,timeDelta2,
      timeReflect_finiteDeriv,centreTime,omegaTime,reflectionSign]
    <;> ring

private theorem atTimeZero_timeSupport (f : Family) (p : ℤ×ℤ) (hp : p.1≠0) :
    toRealSeq (atTimeZero f) p=0 := by
  let T : Parameters →L[ℂ] ℂ := (coeffCLM p).comp
    (embSnd timeWeight parameterWeight).toContinuousLinearMap
  have h : T=0 := by
    apply continuousLinearMap_ext
    intro n
    change toRealSeq (embSnd timeWeight parameterWeight (single n (1:ℂ))) p=0
    rw [embSnd_single,toRealSeq_single]
    simp [show p≠(0,n) from fun e => hp (congrArg Prod.fst e)]
  exact DFunLike.congr_fun h (timeZero f)

set_option linter.unusedSimpArgs false in
private theorem anchorTimeSupport (j : Fin 10) (hj : j.val<3) (p : ℤ×ℤ) (hp : p.1≠0) :
    toRealSeq (markedRows exactDelta j) p=0 := by
  have hz : (toRealSeq (1:Family)) p=0 := by
    rw [one_eq_single_zero,toRealSeq_single]
    simp [show p≠(0:ℤ×ℤ) from fun h => hp (congrArg Prod.fst h)]
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals
    simp only [markedRows,Matrix.cons_val_zero',Matrix.cons_val_succ',
      firstM_value,meanM_value,gammaM_value,toRealSeq_sub,Pi.sub_apply,
      atTimeZero_timeSupport _ _ hp,hz,sub_zero]
    <;> simp [timeMean,toRealSeq_diagCLM,hp]

theorem literalAmbient_mem : literalAmbient∈stateSubmodule := by
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (reflectParameter_fix _).mp (residualParam j)
  · intro j k n hj
    change toRealSeq (markedRows exactDelta j) (-k,n) =
      reflectionSign j*toRealSeq (markedRows exactDelta j) (k,n)
    have h := congrArg (fun f : Family => toRealSeq f (k,n)) (residualTime j hj)
    simpa only [timeReflect_coeff,toRealSeq_smul,Pi.smul_apply,smul_eq_mul] using h
  · intro j k n h
    change toRealSeq (markedRows exactDelta j) (k,n)=0
    by_cases hj : j.val<3
    · exact anchorTimeSupport j hj (k,n) (by simpa [allowedMode,hj] using h)
    · have he : halfSign k≠parityMark j := by
        unfold allowedMode at h
        by_cases hj' : j=5∨j=8
        · have hk : k%2=0 := by simp only [hj,hj',ite_false,ite_true] at h; omega
          norm_num [halfSign,parityMark,hk,hj']
        · have hk : ¬k%2=0 := by simpa [hj,hj'] using h
          norm_num [halfSign,parityMark,hk,hj']
      have z := congrArg (fun f : Family => toRealSeq f (k,n)) (residualHalf j)
      simp only [halfShift_coeff,toRealSeq_smul,Pi.smul_apply,smul_eq_mul] at z
      exact (mul_eq_zero.mp (sub_eq_zero.mpr z |> fun h' => by rwa [←sub_mul] at h')).resolve_left
        (sub_ne_zero.mpr he)

def returnedLiteralResidual : RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State :=
  ⟨sourceReturn literalAmbient,sourceReturn_mem _ literalAmbient_mem⟩

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
