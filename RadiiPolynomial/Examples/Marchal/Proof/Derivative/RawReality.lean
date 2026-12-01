import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyReality
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawStepEquivalence
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.WordVariation

/-! The raw equations respect conjugation. This gives reality by
uniqueness, irrespective of the numerical construction of the return. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
open Complex (I)
open scoped ComplexConjugate Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def familyConjRing : Family →+* Family :=
  coeffConjRingHom.comp (refl familyReflWeight).toRingHom

theorem familyConjRing_apply (x : Family) : familyConjRing x=familyConj x := rfl

theorem familyConj_single (p : ℤ×ℤ) (c : ℂ) :
    familyConj (single p c)=single (-p) (starRingEnd ℂ c) := by
  apply ext_toRealSeq
  funext q
  rw [familyConj_coeff,toRealSeq_single,toRealSeq_single]
  have h : -q=p ↔ q= -p := by
    constructor <;> intro h
    · have hh := congrArg Neg.neg h
      simpa only [neg_neg] using hh
    · rw [h,neg_neg]
  simp only [h]
  split_ifs <;> simp

theorem phase_conj_neg (θ : ℝ) (k : ℤ) :
    starRingEnd ℂ (phase θ (-k))=phase θ k := by
  unfold phase
  rw [←Complex.exp_conj]
  congr 1
  simp

theorem familyConj_timeShift (θ : ℝ) (f : Family) :
    familyConj (timeShift θ f)=timeShift θ (familyConj f) := by
  apply ext_toRealSeq
  funext p
  rw [familyConj_coeff,timeShift,toRealSeq_diagCLM,toRealSeq_diagCLM,familyConj_coeff,map_mul]
  change starRingEnd ℂ (phase θ (-p.1))*_ = phase θ p.1*_
  rw [phase_conj_neg]

theorem familyConj_timeMean (f : Family) : familyConj (timeMean f)=timeMean (familyConj f) := by
  apply ext_toRealSeq
  funext p
  rw [familyConj_coeff,timeMean,toRealSeq_diagCLM,toRealSeq_diagCLM,familyConj_coeff,map_mul]
  change starRingEnd ℂ (if -p.1=0 then (1:ℂ) else 0)*_=(if p.1=0 then 1 else 0)*_
  by_cases h : p.1=0 <;> simp [h]

theorem familyConj_timeReflect (f : Family) :
    familyConj (timeReflect f)=timeReflect (familyConj f) := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n⟩
  rw [familyConj_coeff,timeReflect_coeff,timeReflect_coeff,familyConj_coeff]
  rfl

theorem familyConj_omega : familyConj RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega := by
  change familyConjRing RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=_
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  have ho (c : ℂ) (f : Family) :
      familyConjRing (c • f)=starRingEnd ℂ c • familyConjRing f := by
    change coeffConj (refl familyReflWeight (c • f))=
      starRingEnd ℂ c • coeffConj (refl familyReflWeight f)
    rw [map_smul,map_smulₛₗ]
  have h2 : (starRingEnd ℂ) (2:ℂ)=2 := map_ofNat _ _
  have h4 : (starRingEnd ℂ) (4:ℂ)=4 := map_ofNat _ _
  simp only [map_sub,map_one,ho,map_add,familyConjRing_apply,familyConj_single]
  simp [add_comm (single (0,-1) (1:ℂ):Family),h2,h4]

theorem coeffConj_single_one (p : ℤ×ℤ) :
    coeffConj (single p (1:ℂ):Family)=single p 1 := by
  apply ext_toRealSeq
  funext q
  rw [toRealSeq_coeffConj,toRealSeq_single]
  split_ifs <;> simp

theorem familyConj_atTimeZero (f : Family) :
    familyConj (atTimeZero f)=atTimeZero (familyConj f) := by
  let p := observationLinear Observation.atZero
  let ρ := refl familyReflWeight
  let κ : Family ≃ₗᵢ⋆[ℂ] Family := coeffConj
  have hρ : ρ.toContinuousLinearMap.comp p=p.comp ρ.toContinuousLinearMap := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change ρ (atTimeZero (single (k,n) 1))=atTimeZero (ρ (single (k,n) 1))
    rw [atTimeZero_single,show ρ= refl familyReflWeight from rfl,refl_single,refl_single]
    rw [atTimeZero_single,show (-(0,n):ℤ×ℤ)=(0,-n) by exact Prod.ext (neg_zero : -(0:ℤ)=0) rfl,
      show (-(k,n):ℤ×ℤ)=(-k,-n) from rfl]
  let L : Family →ₗ[ℂ] Family :=
    { toFun := fun x => κ (p (κ x))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intros c x
        simp only [map_smulₛₗ,RingHom.id_apply,starRingEnd_apply,star_star] }
  let Lc : Family →L[ℂ] Family := L.mkContinuous ‖p‖ (by
    intro x
    change ‖κ (p (κ x))‖≤‖p‖*‖x‖
    simpa only [LinearIsometryEquiv.norm_map] using p.le_opNorm (κ x))
  have hκ : Lc=p := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change coeffConj (atTimeZero (coeffConj (single (k,n) 1:Family)))=
      atTimeZero (single (k,n) 1)
    rw [coeffConj_single_one,atTimeZero_single,coeffConj_single_one]
  have hInvolution (x : Family) : κ (κ x)=x := by
    apply ext_toRealSeq
    funext m
    simp only [κ,toRealSeq_coeffConj,RCLike.conj_conj]
  have hz : κ (p (ρ f))=p (κ (ρ f)) := by
    have h := DFunLike.congr_fun hκ (κ (ρ f))
    change κ (p (κ (κ (ρ f)))) = p (κ (ρ f)) at h
    rwa [hInvolution] at h
  change κ (ρ (p f))=p (κ (ρ f))
  have hr : ρ (p f)=p (ρ f) := DFunLike.congr_fun hρ f
  rw [hr,hz]

theorem familyConj_delta (s : ℝ) (f : Family) : familyConj (delta s f)=delta s (familyConj f) := by
  rw [delta,delta,familyConj_sub,familyConj_timeShift]

theorem lowerOrder_conj (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (j : Fin 10) :
    familyConj (lowerOrder x j)=lowerOrder (fun i => familyConj (x i)) j := by
  change familyConjRing (lowerOrder x j) = _
  have hAdd (f g : Family) : familyConj (f+g)=familyConj f+familyConj g :=
    map_add familyConjRing f g
  have hPow (f : Family) (n : ℕ) : familyConj (f^n)=familyConj f^n :=
    map_pow familyConjRing f n
  have h2 : familyConj (2:Family)=2 := map_ofNat familyConjRing 2
  fin_cases j <;>
    simp [lowerOrder,map_sub,map_add,map_mul,map_pow,map_neg,map_one,familyConjRing_apply,
      familyConj_omega,familyConj_delta,familyConj_timeMean,familyConj_atTimeZero,familyConj_timeReflect,
      familyConj_mul,hAdd,hPow,h2]

theorem rawResidual_conj (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (j : Fin 10) (p : ℤ×ℤ) :
    rawResidual (fun i => familyConj (x i)) j p=starRingEnd ℂ (rawResidual x j (-p)) := by
  unfold rawResidual
  rw [←lowerOrder_conj,familyConj_coeff,map_add]
  congr 1
  fin_cases j <;>
    simp [derivativeRows,timeDeriv,familyConj_coeff,map_mul,Fin.isValue]

theorem zero_family_real
    (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hUnique : ∀ y∈closedBall regeneratedCenter (1/10^6),
      (∀ j p,rawResidual (fun i => y.val i) j p=0) → y=x)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    conjState x=x := by
  apply hUnique
  · have hw : ‖conjState x-regeneratedCenter‖=‖x-regeneratedCenter‖ := by
      conv_lhs => rw [←conjState_center]
      exact norm_conjState_sub x regeneratedCenter
    rw [mem_closedBall,dist_eq_norm,hw]
    exact (by simpa only [mem_ball,dist_eq_norm] using hx :
      ‖x-regeneratedCenter‖ < (1/10^6:ℝ)).le
  · intro j p
    change rawResidual (fun i => familyConj (x.val i)) j p=0
    rw [rawResidual_conj,hRaw,map_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
