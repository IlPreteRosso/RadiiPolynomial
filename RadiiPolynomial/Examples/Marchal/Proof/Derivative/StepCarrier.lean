import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralState
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ResidualWords

/-! The bounded Marchal step on the closed state. The raw time derivative
is truncated only in the bounded residual, and the high projection
restores the principal composite. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def truncateDerivative (x : Ambient) : Fin 10 → Family :=
  ![0,0,0,finiteDeriv (x 6),finiteDeriv (x 7),finiteDeriv (x 8),
    finiteDeriv (x 3),finiteDeriv (x 4),finiteDeriv (x 5),finiteDeriv (x 9)]

def boundedRaw (x : Ambient) : Ambient :=
  WithLp.toLp 1 (fun i => truncateDerivative x i+lowerWords exactDelta x i)

private theorem stateParameter {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) :
    reflectParameter (x j)=x j := (reflectParameter_fix _).mpr (((mem_iff_marks _).mp hx).1 j)

private theorem stateHalf {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) :
    halfShift (x j) = parityMark j • x j := by
  apply ext_toRealSeq
  funext p
  rw [halfShift_coeff,toRealSeq_smul]
  change halfSign p.1 * _ = parityMark j * _
  by_cases h : allowedMode j p.1
  · rw [halfSign_of_allowed j p.1 h]
  · have hz : toRealSeq (x j) p = 0 := ((mem_iff_marks _).mp hx).2.2 j p.1 p.2 h
    rw [hz,mul_zero,mul_zero]

private theorem stateTime {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) (h : j≠9) :
    timeReflect (x j) = reflectionSign j • x j := by
  apply ext_toRealSeq
  funext p
  rw [timeReflect_coeff,toRealSeq_smul]
  exact ((mem_iff_marks _).mp hx).2.1 j p.1 p.2 h

private theorem omegaParameter :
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

private theorem parameterDelta (s : ℤ) (f : Family) :
    reflectParameter (exactDelta s f)=exactDelta s (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem parameterDeriv (f : Family) :
    reflectParameter (finiteDeriv f)=finiteDeriv (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem parameterMean (f : Family) :
    reflectParameter (timeMean f)=timeMean (reflectParameter f) :=
  reflectParameter_diag _ _ _ (by intros; rfl) f

private theorem halfDelta (s : ℤ) (f : Family) :
    halfShift (exactDelta s f)=exactDelta s (halfShift f) := halfShift_diag _ _ _ f

private theorem halfDeriv (f : Family) :
    halfShift (finiteDeriv f)=finiteDeriv (halfShift f) := halfShift_diag _ _ _ f

private theorem halfAtZero (f : Family) : halfShift (atTimeZero f)=atTimeZero f :=
  (fixed_embed (timeZero f)).2
private theorem timeAtZero (f : Family) : timeReflect (atTimeZero f)=atTimeZero f :=
  (fixed_embed (timeZero f)).1

theorem exactDelta_two (f : Family) : exactDelta 2 f=delta 2 f := by
  simpa only [Int.cast_ofNat] using exactDelta_eq_delta (2:ℤ) f

private theorem timeDeltaOne (f : Family) :
    timeReflect (exactDelta 1 f)=exactDelta 2 (timeReflect f) := (timeReflect_exactDelta f).1
private theorem timeDeltaTwo (f : Family) :
    timeReflect (exactDelta 2 f)=exactDelta 1 (timeReflect f) := (timeReflect_exactDelta f).2

set_option linter.unusedSimpArgs false in
theorem rawParameter {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) :
    reflectParameter (boundedRaw x j)=boundedRaw x j := by
  change reflectParameter (truncateDerivative x j+lowerWords exactDelta x j)=_
  change _ = truncateDerivative x j+lowerWords exactDelta x j
  rw [exactLowerWords]
  have hTwo : reflectParameter (2:Family) = (2:Family) := map_ofNat _ _
  fin_cases j <;>
    simp only [truncateDerivative,lowerOrder,Matrix.cons_val_zero',Matrix.cons_val_succ',
      ← exactDelta_one,← exactDelta_two, map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_zero,
      reflectParameter_atTimeZero,parameterDelta,parameterDeriv,parameterMean,
      reflectParameter_timeReflect,stateParameter hx,omegaParameter,hTwo]

theorem rawHalf {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) :
    halfShift (boundedRaw x j)=parityMark j • boundedRaw x j := by
  change halfShift (truncateDerivative x j+lowerWords exactDelta x j)=
    parityMark j • (truncateDerivative x j+lowerWords exactDelta x j)
  rw [exactLowerWords]
  have hTwo : halfShift (2:Family) = (2:Family) := map_ofNat _ _
  fin_cases j <;>
    norm_num [truncateDerivative,lowerOrder,Matrix.cons_val_zero',← exactDelta_one,← exactDelta_two,
      halfAtZero,halfShift_timeMean,halfDelta,halfDeriv,halfShift_timeReflect,
      stateHalf hx,omegaHalf,parityMark,hTwo]

theorem rawTime {x : Ambient} (hx : x ∈ stateSubmodule) (j : Fin 10) (hj : j≠9) :
    timeReflect (boundedRaw x j)=reflectionSign j • boundedRaw x j := by
  change timeReflect (truncateDerivative x j+lowerWords exactDelta x j)=
    reflectionSign j • (truncateDerivative x j+lowerWords exactDelta x j)
  rw [exactLowerWords]
  have hTwo : timeReflect (2:Family) = (2:Family) := map_ofNat _ _
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals
    norm_num [truncateDerivative,lowerOrder,Matrix.cons_val_zero',← exactDelta_one,← exactDelta_two,
      timeAtZero,timeReflect_timeMean,timeReflect_sq,timeDeltaOne,timeDeltaTwo,
      timeReflect_finiteDeriv,stateTime hx,omegaTime,reflectionSign,hTwo]
  all_goals ring

theorem atTimeZero_timeSupport (f : Family) (p : ℤ×ℤ) (hp : p.1≠0) :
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
theorem anchors_timeSupport (x : Ambient) (j : Fin 10) (hj : j.val<3) (p : ℤ×ℤ) (hp : p.1≠0) :
    toRealSeq (boundedRaw x j) p=0 := by
  have hz : (toRealSeq (1:Family)) p=0 := by
    rw [one_eq_single_zero,toRealSeq_single]
    simp [show p≠(0:ℤ×ℤ) from fun h => hp (congrArg Prod.fst h)]
  change toRealSeq (truncateDerivative x j+lowerWords exactDelta x j) p=0
  rw [exactLowerWords]
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals
    simp only [truncateDerivative,lowerOrder,Matrix.cons_val_zero',Matrix.cons_val_succ',zero_add,
      toRealSeq_sub,Pi.sub_apply,atTimeZero_timeSupport _ _ hp,hz,timeMean,
      toRealSeq_diagCLM,hp,ite_false,zero_mul,sub_zero]

theorem boundedRaw_mem {x : Ambient} (hx : x ∈ stateSubmodule) :
    boundedRaw x ∈ stateSubmodule := by
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (reflectParameter_fix _).mp (rawParameter hx j)
  · intro j k n hj
    have h := congrArg (fun f : Family => toRealSeq f (k,n)) (rawTime hx j hj)
    simpa only [timeReflect_coeff,toRealSeq_smul,Pi.smul_apply,smul_eq_mul] using h
  · intro j k n h
    by_cases hj : j.val<3
    · exact anchors_timeSupport x j hj (k,n) (by simpa [allowedMode,hj] using h)
    · have he : halfSign k≠parityMark j := by
        unfold allowedMode at h
        by_cases hj' : j=5∨j=8
        · have hk : k%2=0 := by simp only [hj,hj',ite_false,ite_true] at h; omega
          norm_num [halfSign,parityMark,hk,hj']
        · have hk : ¬k%2=0 := by simpa [hj,hj'] using h
          norm_num [halfSign,parityMark,hk,hj']
      have z := congrArg (fun f : Family => toRealSeq f (k,n)) (rawHalf hx j)
      simp only [halfShift_coeff,toRealSeq_smul,Pi.smul_apply,smul_eq_mul] at z
      have hz : (halfSign k-parityMark j)*toRealSeq (boundedRaw x j) (k,n)=0 := by
        rw [sub_mul,z,sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)

def highInput (x : Ambient) : Ambient :=
  WithLp.toLp 1 (fun j => if j.val<3 then 0 else highProject (x j))

theorem highInput_mem {x : Ambient} (hx : x∈stateSubmodule) :
    highInput x ∈ stateSubmodule := by
  rcases (mem_iff_marks x).mp hx with ⟨hp,ht,hm⟩
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro j k n
    change toRealSeq (if j.val<3 then 0 else highProject (x j)) (k,-n)=
      toRealSeq (if j.val<3 then 0 else highProject (x j)) (k,n)
    by_cases h : j.val<3 <;> simp [h,highProject,toRealSeq_diagCLM,hp j k n,toRealSeq_zero]
  · intro j k n hj
    change toRealSeq (if j.val<3 then 0 else highProject (x j)) (-k,n)=
      reflectionSign j*toRealSeq (if j.val<3 then 0 else highProject (x j)) (k,n)
    by_cases h : j.val<3
    · simp [h,toRealSeq_zero]
    · simp [h,highProject,toRealSeq_diagCLM,ht j k n hj]
  · intro j k n hj
    change toRealSeq (if j.val<3 then 0 else highProject (x j)) (k,n)=0
    by_cases h : j.val<3 <;> simp [h,highProject,toRealSeq_diagCLM,hm j k n hj,toRealSeq_zero]

def stepAmbient (x : Ambient) : Ambient := highInput x+sourceReturn (boundedRaw x)

def validatedStep (x : RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State) : RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State :=
  ⟨stepAmbient x.val,Submodule.add_mem _ (highInput_mem x.property)
    (sourceReturn_mem _ (boundedRaw_mem x.property))⟩

theorem center_raw_eq : boundedRaw regeneratedAmbient = literalAmbient := by
  change WithLp.toLp 1
      (fun i => truncateDerivative regeneratedAmbient i+lowerWords exactDelta regeneratedAmbient i) =
    WithLp.toLp 1 (markedRows exactDelta)
  apply congrArg (WithLp.toLp 1)
  funext i
  rw [exactLowerWords,literalRow_value]
  rfl

theorem center_high_zero : highInput regeneratedAmbient=0 := by
  ext i
  change (if i.val<3 then 0 else highProject (regenerated i))=0
  split_ifs with h
  · rfl
  · apply ext_toRealSeq
    funext p
    rw [highProject,toRealSeq_diagCLM,regenerated_coeff,toRealSeq_zero]
    by_cases hh : 70<p.1.natAbs
    · have ht : ¬indexed 70 20 p := fun b => (not_le_of_gt hh) ((indexed_iff_abs _ _ _).mp b).1
      simp [hh,ht]
    · simp [hh]

theorem validatedStep_center : validatedStep regeneratedCenter=returnedLiteralResidual := by
  apply Subtype.ext
  change highInput regeneratedAmbient+sourceReturn (boundedRaw regeneratedAmbient)=
    sourceReturn literalAmbient
  rw [center_raw_eq,center_high_zero,zero_add]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
