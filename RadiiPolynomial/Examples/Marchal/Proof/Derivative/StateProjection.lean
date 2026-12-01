import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative

/-! Contractive projection onto the actual marked state. This is used
to restrict derivatives and compute column bounds on arbitrary ambient
atoms, while the bounded step itself preserves the marked state. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

abbrev idFamily : Family →L[ℂ] Family := ContinuousLinearMap.id ℂ Family

def paramProjection : Family →L[ℂ] Family :=
  (1/2:ℂ) • (idFamily+reflectParameter.toContinuousLinearMap)

def signedTimeProjection (j : Fin 10) : Family →L[ℂ] Family :=
  if j=9 then idFamily else (1/2:ℂ) • (idFamily+reflectionSign j • timeReflect.toContinuousLinearMap)

def allowedProjection (j : Fin 10) : Family →L[ℂ] Family :=
  diagCLM (fun p => if allowedMode j p.1 then 1 else 0) 1 (fun p => by split_ifs <;> simp)

def rowStateProjection (j : Fin 10) : Family →L[ℂ] Family :=
  paramProjection.comp ((signedTimeProjection j).comp (allowedProjection j))

theorem norm_reflectParameter_le : ‖reflectParameter.toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖reflectParameter f‖≤1*‖f‖
  unfold reflectParameter autMap
  exact norm_liftAlgHom_apply_le _ _ _ _ _ f

theorem norm_timeReflect_le : ‖timeReflect.toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖timeReflect f‖≤1*‖f‖
  simpa only [one_mul] using norm_reflect_le f

private theorem norm_half : ‖(1/2:ℂ)‖=1/2 := by
  rw [norm_div,norm_one,show ‖(2:ℂ)‖=2 by norm_num]

theorem norm_paramProjection_le : ‖paramProjection‖≤1 := by
  unfold paramProjection
  rw [norm_smul,norm_half]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
  have hid : ‖idFamily‖≤1 := ContinuousLinearMap.norm_id_le
  linarith [norm_reflectParameter_le]

private theorem norm_sign (j : Fin 10) : ‖reflectionSign j‖=1 := by
  unfold reflectionSign
  split_ifs <;> simp

private theorem sign_square (j : Fin 10) : reflectionSign j*reflectionSign j=1 := by
  unfold reflectionSign
  split_ifs <;> norm_num

theorem norm_signedTimeProjection_le (j : Fin 10) : ‖signedTimeProjection j‖≤1 := by
  unfold signedTimeProjection
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · rw [norm_smul,norm_half]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
    rw [norm_smul,norm_sign,one_mul]
    have hid : ‖idFamily‖≤1 := ContinuousLinearMap.norm_id_le
    linarith [norm_timeReflect_le]

theorem norm_allowedProjection_le (j : Fin 10) : ‖allowedProjection j‖≤1 := by
  unfold allowedProjection
  exact norm_diagCLM_le _ _ _ zero_le_one

theorem rowStateProjection_norm (j : Fin 10) : ‖rowStateProjection j‖≤1 := by
  unfold rowStateProjection
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h : ‖(signedTimeProjection j).comp (allowedProjection j)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_signedTimeProjection_le j) (norm_allowedProjection_le j)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (mul_le_mul norm_paramProjection_le h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem paramProjection_coeff (f : Family) (k n : ℤ) :
    toRealSeq (paramProjection f) (k,n) =
      (1/2:ℂ)*(toRealSeq f (k,n)+toRealSeq f (k,-n)) := by
  simp [paramProjection,smul_apply,add_apply,toRealSeq_smul,toRealSeq_add,reflectParameter_coeff]
  ring

theorem signedTimeProjection_coeff (j : Fin 10) (f : Family) (k n : ℤ) :
    toRealSeq (signedTimeProjection j f) (k,n) =
      if j=9 then toRealSeq f (k,n)
      else (1/2:ℂ)*(toRealSeq f (k,n)+reflectionSign j*toRealSeq f (-k,n)) := by
  by_cases h : j=9
  · simp [signedTimeProjection,h]
  · simp [signedTimeProjection,h,smul_apply,add_apply,toRealSeq_smul,toRealSeq_add,
      timeReflect_coeff]
    ring

theorem allowedProjection_coeff (j : Fin 10) (f : Family) (k n : ℤ) :
    toRealSeq (allowedProjection j f) (k,n) =
      if allowedMode j k then toRealSeq f (k,n) else 0 := by
  rw [allowedProjection,toRealSeq_diagCLM]
  split_ifs <;> simp

private theorem allowed_neg_iff (i : Fin 10) (k : ℤ) : allowedMode i (-k)↔allowedMode i k := by
  unfold allowedMode
  split_ifs <;> omega

theorem rowProjected_even (i : Fin 10) (f : Family) : familyParamEven (rowStateProjection i f) := by
  intro k n
  simp only [rowStateProjection,ContinuousLinearMap.comp_apply,paramProjection_coeff,neg_neg]
  ring

theorem rowProjected_time (i : Fin 10) (hi : i≠9) (f : Family) (k n : ℤ) :
    toRealSeq (rowStateProjection i f) (-k,n) =
      reflectionSign i*toRealSeq (rowStateProjection i f) (k,n) := by
  simp only [rowStateProjection,ContinuousLinearMap.comp_apply,paramProjection_coeff,
    signedTimeProjection_coeff,hi,ite_false,neg_neg]
  linear_combination
    -((1/2:ℂ)*(1/2:ℂ)*
      (toRealSeq (allowedProjection i f) (-k,n)+toRealSeq (allowedProjection i f) (-k,-n)))*
      sign_square i

theorem rowProjected_support (i : Fin 10) (f : Family) (k n : ℤ)
    (hk : ¬allowedMode i k) : toRealSeq (rowStateProjection i f) (k,n)=0 := by
  have hn : ¬allowedMode i (-k) := fun h => hk ((allowed_neg_iff i k).mp h)
  simp only [rowStateProjection,ContinuousLinearMap.comp_apply,paramProjection_coeff,
    signedTimeProjection_coeff,allowedProjection_coeff,hk,hn,ite_false,mul_zero,add_zero,ite_self]

theorem rowProjected_fix (x : Ambient) (hx : x∈stateSubmodule) (i : Fin 10) :
    rowStateProjection i (x i)=x i := by
  rcases (mem_iff_marks x).mp hx with ⟨hP,hT,hS⟩
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n⟩
  simp only [rowStateProjection,ContinuousLinearMap.comp_apply,paramProjection_coeff,
    signedTimeProjection_coeff,allowedProjection_coeff]
  by_cases ha : allowedMode i k
  · have hb := (allowed_neg_iff i k).mpr ha
    by_cases hi : i=9
    · subst i
      rw [ite_eq_left ha,ite_eq_left ha,ite_eq_left rfl,ite_eq_left rfl,hP 9 k n]
      ring
    · simp only [ha,hb,hi,ite_true,ite_false,hT i k n hi,hT i k (-n) hi,hP i k n]
      linear_combination ((1/2:ℂ)*toRealSeq (x i) (k,n))*sign_square i
  · have hb : ¬allowedMode i (-k) := fun h => ha ((allowed_neg_iff i k).mp h)
    simp only [ha,hb,ite_false,mul_zero,add_zero,ite_self,hS i k n ha]

def ambientProjection : Ambient →L[ℂ] Ambient :=
  gatherRows (fun i => (rowStateProjection i).comp (rowProject i))

theorem ambientProjection_apply (x : Ambient) (i : Fin 10) :
    ambientProjection x i = rowStateProjection i (x i) := by
  rw [ambientProjection,gatherRows_apply]
  rfl

theorem ambientProjection_mem (x : Ambient) : ambientProjection x ∈ stateSubmodule := by
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [ambientProjection_apply]
    exact rowProjected_even i _
  · intro i k n hi
    rw [ambientProjection_apply]
    exact rowProjected_time i hi _ k n
  · intro i k n hi
    rw [ambientProjection_apply]
    exact rowProjected_support i _ k n hi

def stateProjection : Ambient →L[ℂ] RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State :=
  ambientProjection.codRestrict stateSubmodule ambientProjection_mem

theorem norm_stateProjection_le : ‖stateProjection‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖ambientProjection x‖≤1*‖x‖
  rw [one_mul,sumNorm,sumNorm x]
  exact Finset.sum_le_sum fun i _ => by
    rw [ambientProjection_apply]
    simpa only [one_mul] using (rowStateProjection i).le_of_opNorm_le (rowStateProjection_norm i) (x i)

theorem stateProjection_fix (x : RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State) : stateProjection x.val=x := by
  apply Subtype.ext
  ext i
  change (ambientProjection x.val) i=x.val i
  rw [ambientProjection_apply,rowProjected_fix x.val x.property]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
