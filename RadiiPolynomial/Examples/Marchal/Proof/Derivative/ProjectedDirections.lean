import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StateProjection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnAtoms

/-! Projecting a unit ambient atom gives the corresponding marked
time direction, with the exact normalization of its paired modes. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem timeReflect_unit (k n : ℤ) :
    timeReflect (single (k,n) (1:ℂ))=single (-k,n) 1 := by
  rw [timeReflect,autMap_single]
  rfl

theorem signedTimeProjection_single (j : Fin 10) (k n : ℤ) :
    signedTimeProjection j (single (k,n) (1:ℂ)) =
      if j=9 then single (k,n) 1
      else (1/2:ℂ) • ((single (k,n) (1:ℂ):Family)+reflectionSign j • single (-k,n) 1) := by
  by_cases h : j=9
  · simp [signedTimeProjection,h]
  · simp [signedTimeProjection,h,add_apply,smul_apply,timeReflect_unit]

theorem norm_two_complex : ‖(2:ℂ)‖=2 := by norm_num

theorem representativeAbs (j : Fin 10) (k : ℤ) :
    (representativeMode j k).natAbs=k.natAbs := by
  unfold representativeMode
  split_ifs
  · exact Int.natAbs_natCast _
  · rfl

theorem signedTimeProjection_direction (j : Fin 10) (k n : ℤ) (he : eligibleMode j k) :
    ∃ c : ℂ,
      signedTimeProjection j (single (k,n) 1)=c • timeDirection j (representativeMode j k) n ∧
      ‖c‖*((directionAtoms j (representativeMode j k)).length:ℝ)=1 := by
  rw [signedTimeProjection_single]
  by_cases h9 : j=9
  · subst j
    refine ⟨1,?_,?_⟩
    · simp [timeDirection,directionAtoms,representativeMode,isSine,gaussianValue,gauss]
    · simp [directionAtoms,representativeMode,isSine]
  rw [ite_eq_right h9]
  by_cases hPair : 3 ≤ j.val ∧ j.val ≤ 8
  · have hRep : representativeMode j k=(k.natAbs:ℤ) := by simp [representativeMode,hPair]
    rw [hRep]
    by_cases hk : k=0
    · subst k
      have hs : ¬isSine j=true := fun h => he.2 ⟨h,rfl⟩
      have hs' : ¬(j=4∨j=6∨j=8) := fun h => hs (decide_eq_true h)
      refine ⟨1,?_,?_⟩
      · simp only [timeDirection,directionAtoms,hs,reflectionSign,hs',gaussianValue,gauss,
          Int.natAbs_zero,ite_false,one_smul,neg_zero]
        rw [←two_smul ℂ,smul_smul]
        norm_num
      · simp [directionAtoms,hs]
    · by_cases hp : 0 ≤ k
      · have hkn : (k.natAbs:ℤ)=k := by omega
        rw [hkn]
        by_cases hs : isSine j=true
        · have hS : j=4∨j=6∨j=8 := of_decide_eq_true hs
          refine ⟨I/2,?_,?_⟩
          · simp only [timeDirection,directionAtoms,hs,ite_true,List.map_cons,List.map_nil,
              List.sum_cons,List.sum_nil,add_zero,reflectionSign,hS,gaussianValue,gauss,
              Int.cast_zero,Int.cast_one,Int.cast_neg,zero_add,mul_one,mul_neg,neg_smul,
              smul_add]
            rw [single_smul (k,n) (-I),single_smul (-k,n) I,smul_smul,smul_smul]
            have c₁ : I/2*(-I)=1/2 := by
              rw [show I/2*(-I)=-(I*I)/2 by ring,Complex.I_mul_I]
              norm_num
            have c₂ : I/2*I= -(1/2) := by
              rw [show I/2*I=(I*I)/2 by ring,Complex.I_mul_I]
              ring
            simp [c₁,c₂,neg_smul]
          · norm_num [directionAtoms,hs,norm_div,norm_two_complex]
        · have hS : ¬(j=4∨j=6∨j=8) := fun h => hs (decide_eq_true h)
          refine ⟨1/2,?_,?_⟩
          · simp [timeDirection,directionAtoms,hs,hPair,hk,reflectionSign,hS,gaussianValue,gauss]
          · norm_num [directionAtoms,hs,hPair,hk,norm_div,norm_two_complex]
      · have hkn : (k.natAbs:ℤ)= -k := by omega
        have hnk : -k≠0 := neg_ne_zero.mpr hk
        rw [hkn]
        by_cases hs : isSine j=true
        · have hS : j=4∨j=6∨j=8 := of_decide_eq_true hs
          refine ⟨-I/2,?_,?_⟩
          · simp only [timeDirection,directionAtoms,hs,ite_true,List.map_cons,List.map_nil,
              List.sum_cons,List.sum_nil,add_zero,reflectionSign,hS,gaussianValue,gauss,
              Int.cast_zero,Int.cast_one,Int.cast_neg,zero_add,mul_one,mul_neg,neg_smul,
              smul_add,neg_neg]
            rw [single_smul (-k,n) (-I),single_smul (k,n) I,smul_smul,smul_smul]
            have c₁ : (-I)/2*(-I)= -(1/2) := by
              rw [show (-I)/2*(-I)=(I*I)/2 by ring,Complex.I_mul_I]
              ring
            have c₂ : (-I)/2*I=1/2 := by
              rw [show (-I)/2*I=-(I*I)/2 by ring,Complex.I_mul_I]
              norm_num
            simp only [c₁,c₂,neg_smul]
            rw [add_comm]
            simp
          · norm_num [directionAtoms,hs,norm_div,norm_two_complex]
        · have hS : ¬(j=4∨j=6∨j=8) := fun h => hs (decide_eq_true h)
          refine ⟨1/2,?_,?_⟩
          · simp [timeDirection,directionAtoms,hs,hPair,hnk,reflectionSign,hS,gaussianValue,gauss,add_comm]
          · norm_num [directionAtoms,hs,hPair,hnk,norm_div,norm_two_complex]
  · have hj : j.val<3 := by
      have hm : j.val<10 := j.isLt
      have hneq : j.val≠9 := fun h => h9 (Fin.ext h)
      omega
    have hk : k=0 := by simpa [allowedMode,hj] using he.1
    have hS : ¬(j=4∨j=6∨j=8) := by
      rintro (rfl|rfl|rfl) <;> norm_num at hj
    subst k
    refine ⟨1,?_,?_⟩
    · simp [timeDirection,directionAtoms,representativeMode,hPair,isSine,hS,reflectionSign,
        gaussianValue,gauss,←two_smul ℂ,smul_smul]
    · simp [directionAtoms,representativeMode,hPair,isSine,hS]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
