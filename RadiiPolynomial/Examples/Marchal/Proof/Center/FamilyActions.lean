import RadiiPolynomial.Examples.Marchal.Proof.Center.FiniteSynthesis
import RadiiPolynomial.Examples.Marchal.Proof.Center.ReturnHeadSymmetry
import RadiiPolynomial.Examples.Marchal.Proof.Family.DelayConstants

/-! Coefficient actions used to prove that the literal residual and its
return stay in the closed Fourier–Chebyshev symmetry state. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal.Internal.DelayConstants
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def reflectParameter : Family →A[ℂ] Family :=
  autMap (AddEquiv.prodCongr (AddEquiv.refl ℤ) (AddEquiv.neg ℤ))
    (fun p => by
      rw [WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight]
      change timeWeight p.1 * 1 ≤ timeWeight p.1 * 1
      exact le_rfl)

theorem reflectParameter_coeff (f : Family) (p : ℤ×ℤ) :
    toRealSeq (reflectParameter f) p = toRealSeq f (p.1,-p.2) := by
  let L : Family →L[ℂ] ℂ := (coeffCLM p).comp reflectParameter.toContinuousLinearMap
  have h : L=coeffCLM (p.1,-p.2) := by
    apply continuousLinearMap_ext
    intro q
    change toRealSeq (reflectParameter (single q (1:ℂ))) p =
      toRealSeq (single q (1:ℂ) : Family) (p.1,-p.2)
    rw [reflectParameter,autMap_single,toRealSeq_single,toRealSeq_single]
    change (if p=(q.1,-q.2) then (1:ℂ) else 0) = if (p.1,-p.2)=q then 1 else 0
    have he : p=(q.1,-q.2) ↔ (p.1,-p.2)=q := by
      rcases p with ⟨k,n⟩
      rcases q with ⟨l,m⟩
      simp only [Prod.mk.injEq]
      omega
    simp only [he]
  exact DFunLike.congr_fun h f

theorem reflectParameter_fix (f : Family) : reflectParameter f=f ↔ familyParamEven f := by
  constructor
  · intro h k n
    rw [← reflectParameter_coeff f (k,n),h]
  · intro h
    apply ext_toRealSeq
    funext p
    rw [reflectParameter_coeff,h p.1 p.2]

def halfSign (k : ℤ) : ℂ := if k%2=0 then 1 else -1

private theorem norm_halfSign (k : ℤ) : ‖halfSign k‖=1 := by
  unfold halfSign
  split_ifs <;> simp

private theorem halfSign_add (k l : ℤ) : halfSign (k+l)=halfSign k*halfSign l := by
  unfold halfSign
  split_ifs <;> first | omega | ring

def halfShift : Family →A[ℂ] Family :=
  liftAlgHom (fun p : ℤ×ℤ => (single p (halfSign p.1) : Family)) 1
    (fun p => by simp only [norm_single,norm_halfSign,one_mul,le_refl])
    (by change (single (0:ℤ×ℤ) 1 : Family)=1; exact one_eq_single_zero.symm)
    (fun p q => by rw [single_mul_single]; exact congrArg (single (p+q)) (halfSign_add p.1 q.1))

theorem halfShift_coeff (f : Family) (p : ℤ×ℤ) :
    toRealSeq (halfShift f) p = halfSign p.1 * toRealSeq f p := by
  let L : Family →L[ℂ] ℂ := (coeffCLM p).comp halfShift.toContinuousLinearMap
  have h : L=halfSign p.1 • coeffCLM p := by
    apply continuousLinearMap_ext
    intro q
    change toRealSeq (halfShift (single q (1:ℂ))) p =
      halfSign p.1 * toRealSeq (single q (1:ℂ) : Family) p
    rw [halfShift,liftAlgHom_single,toRealSeq_single,toRealSeq_single]
    by_cases H : p=q <;> simp [H]
  exact DFunLike.congr_fun h f

theorem reflectParameter_diag (s : ℤ×ℤ→ℂ) (C : ℝ) (h : ∀ p, ‖s p‖≤C)
    (hs : ∀ k n : ℤ,s (k,-n)=s (k,n)) (f : Family) :
    reflectParameter (diagCLM s C h f) = diagCLM s C h (reflectParameter f) := by
  apply ext_toRealSeq
  funext p
  rw [reflectParameter_coeff,toRealSeq_diagCLM,toRealSeq_diagCLM,reflectParameter_coeff]
  rw [show s (p.1,-p.2)=s p from hs p.1 p.2]

theorem halfShift_diag (s : ℤ×ℤ→ℂ) (C : ℝ) (h : ∀ p, ‖s p‖≤C) (f : Family) :
    halfShift (diagCLM s C h f) = diagCLM s C h (halfShift f) := by
  apply ext_toRealSeq
  funext p
  rw [halfShift_coeff,toRealSeq_diagCLM,toRealSeq_diagCLM,halfShift_coeff]
  ring

theorem reflectParameter_timeReflect (f : Family) :
    reflectParameter (timeReflect f) = timeReflect (reflectParameter f) := by
  apply ext_toRealSeq
  funext p
  simp only [reflectParameter_coeff,timeReflect_coeff]

theorem halfShift_timeReflect (f : Family) :
    halfShift (timeReflect f) = timeReflect (halfShift f) := by
  apply ext_toRealSeq
  funext p
  simp only [halfShift_coeff,timeReflect_coeff]
  have hs : halfSign (-p.1)=halfSign p.1 := by
    unfold halfSign
    split_ifs <;> first | rfl | omega
  rw [hs]

theorem timeReflect_sq (f : Family) : timeReflect (timeReflect f)=f := by
  apply ext_toRealSeq
  funext p
  simp only [timeReflect_coeff,neg_neg]

theorem reflectParameter_atTimeZero (f : Family) :
    reflectParameter (atTimeZero f) = atTimeZero (reflectParameter f) := by
  let obs : Family →L[ℂ] Family := (embSnd timeWeight parameterWeight).toContinuousLinearMap.comp
    timeZero.toContinuousLinearMap
  have hc :
      reflectParameter.toContinuousLinearMap.comp obs = obs.comp reflectParameter.toContinuousLinearMap := by
    apply continuousLinearMap_ext
    intro p
    change reflectParameter (atTimeZero (single p (1:ℂ))) =
      atTimeZero (reflectParameter (single p (1:ℂ)))
    rw [atTimeZero_single]
    have ht : reflectParameter (single p (1:ℂ)) = single (p.1,-p.2) (1:ℂ) := by
      rw [reflectParameter,autMap_single]
      rfl
    rw [ht,atTimeZero_single,reflectParameter,autMap_single]
    rfl
  exact DFunLike.congr_fun hc f

theorem fixed_embed (h : Parameters) :
    timeReflect (embSnd timeWeight parameterWeight h) = embSnd timeWeight parameterWeight h ∧
      halfShift (embSnd timeWeight parameterWeight h) = embSnd timeWeight parameterWeight h := by
  let E : Parameters →A[ℂ] Family := embSnd timeWeight parameterWeight
  have ht : timeReflect.comp E = E := by
    apply continuousAlgHom_ext
    intro p
    change timeReflect (E (single p (1:ℂ))) = E (single p (1:ℂ))
    rw [show E (single p (1:ℂ))=single (0,p) (1:ℂ) from embSnd_single _ _ _]
    rw [timeReflect,autMap_single]
    rfl
  have hh : halfShift.comp E = E := by
    apply continuousAlgHom_ext
    intro p
    change halfShift (E (single p (1:ℂ))) = E (single p (1:ℂ))
    rw [show E (single p (1:ℂ))=single (0,p) (1:ℂ) from embSnd_single _ _ _]
    rw [halfShift,liftAlgHom_single]
    rfl
  exact ⟨DFunLike.congr_fun ht h,DFunLike.congr_fun hh h⟩

theorem timeReflect_timeMean (f : Family) : timeReflect (timeMean f)=timeMean f := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n⟩
  simp only [timeMean,timeReflect_coeff,toRealSeq_diagCLM]
  by_cases h : k=0 <;> simp [h]

theorem halfShift_timeMean (f : Family) : halfShift (timeMean f)=timeMean f := by
  apply ext_toRealSeq
  funext p
  simp only [halfShift_coeff,timeMean,toRealSeq_diagCLM]
  by_cases h : p.1=0 <;> simp [h,halfSign]

theorem timeReflect_finiteDeriv (f : Family) :
    timeReflect (finiteDeriv f) = -(finiteDeriv (timeReflect f)) := by
  apply ext_toRealSeq
  funext p
  simp only [finiteDeriv,derivSymbol,timeReflect_coeff,toRealSeq_diagCLM,toRealSeq_neg,
    Pi.neg_apply,Int.natAbs_neg,Int.cast_neg]
  by_cases h : p.1.natAbs≤70 <;> simp [h]

private theorem phase_at_integer (s k : ℤ) :
    RadiiPolynomial.Examples.Marchal.phase ((s:ℝ)*RadiiPolynomial.Examples.Marchal.angle) k =
      RadiiPolynomial.Examples.Marchal.phase RadiiPolynomial.Examples.Marchal.angle (s*k) := by
  unfold RadiiPolynomial.Examples.Marchal.phase
  push_cast
  congr 1
  ring

theorem exactSymbol_reverse (k : ℤ) :
    exactSymbol 1 (-k)=exactSymbol 2 k ∧ exactSymbol 2 (-k)=exactSymbol 1 k := by
  unfold exactSymbol
  simp only [phase_at_integer,phase_angle_mod]
  have h₁ : ((1:ℤ)*(-k))%3=(2*k)%3 := by omega
  have h₂ : ((2:ℤ)*(-k))%3=(1*k)%3 := by omega
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem timeReflect_exactDelta (f : Family) :
    timeReflect (exactDelta 1 f)=exactDelta 2 (timeReflect f) ∧
    timeReflect (exactDelta 2 f)=exactDelta 1 (timeReflect f) := by
  constructor
  · apply ext_toRealSeq
    funext p
    simp only [exactDelta,timeReflect_coeff,toRealSeq_diagCLM,(exactSymbol_reverse p.1).1]
  · apply ext_toRealSeq
    funext p
    simp only [exactDelta,timeReflect_coeff,toRealSeq_diagCLM,(exactSymbol_reverse p.1).2]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
