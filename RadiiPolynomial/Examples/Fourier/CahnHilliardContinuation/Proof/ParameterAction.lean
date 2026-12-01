import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.HeadProjection

/-! The row read, assembly and normalized preconditioner respect
multiplication by the full parameter coefficient algebra. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

private theorem preserve_parameter_products (L : Family →L[ℂ] Family)
    (h : ∀ p v, L (v*familyAtom (0,p)) = L v * familyAtom (0,p))
    (x b : Family) (hb : SpatialBand 0 b) : L (x*b) = L x*b := by
  let l := L.comp (mulLeftCLM x)
  let r := mulLeftCLM (L x)
  change l b = r b
  rw [← (hasSum_single_mapCLM l b).tsum_eq,← (hasSum_single_mapCLM r b).tsum_eq]
  apply tsum_congr
  intro i
  by_cases hi : i.1=0
  · have he := show i=(0,i.2) from Prod.ext hi rfl
    rw [single_smul,map_smul,map_smul]
    congr 1
    change L (x*familyAtom i)=L x*familyAtom i
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    exact h i.2 x
  · have hpos : 0 < i.1.natAbs := Int.natAbs_pos.mpr hi
    rw [hb i hpos,single_smul,zero_smul,map_zero,map_zero]

private theorem dropAtom (u : Grid) :
    familyDropConstant (familyAtom u) = dropConstant u.1 • familyAtom u := by
  rw [familyDropConstant,diagCLM_single,Function.comp_apply,mul_one,single_smul]

private def zeroSymbol (n : Grid) : ℂ := if n.1=0 then 1 else 0

private def zeroCut : Family →L[ℂ] Family :=
  diagCLM zeroSymbol 1 (fun n => by unfold zeroSymbol; split_ifs <;> simp)

private theorem zeroCut_complement : zeroCut = ContinuousLinearMap.id ℂ Family-familyDropConstant := by
  apply continuousLinearMap_ext
  intro n
  rw [zeroCut,diagCLM_single,mul_one,single_smul,sub_apply,
    ContinuousLinearMap.id_apply,dropAtom,zeroSymbol,dropConstant]
  split_ifs <;> simp

theorem normalized_cut (x : Family) :
    normalizedPreconditioner x = preconditionedLinear x+regeneratedInverse (x-familyDropConstant x) := by
  change preconditionedLinear x+regeneratedInverse (zeroCut x) = _
  rw [zeroCut_complement,sub_apply,ContinuousLinearMap.id_apply]

private theorem drop_parameter (p : ℤ×ℤ) (x : Family) :
    familyDropConstant (x*familyAtom (0,p)) = familyDropConstant x*familyAtom (0,p) := by
  have h : familyDropConstant.comp (parameterShift p) =
      (parameterShift p).comp familyDropConstant := by
    apply continuousLinearMap_ext
    intro n
    simp only [ContinuousLinearMap.comp_apply,parameterShift,mulRightCLM_apply,single_mul_single,mul_one]
    rw [dropAtom,dropAtom,smul_mul_assoc,single_mul_single,mul_one]
    simp only [Prod.fst_add,add_zero]
  exact congrArg (fun L : Family →L[ℂ] Family => L x) h

private theorem normalized_parameter (p : ℤ×ℤ) (x : Family) :
    normalizedPreconditioner (x*familyAtom (0,p)) = normalizedPreconditioner x*familyAtom (0,p) := by
  have hL := congrArg (fun L : Family →L[ℂ] Family => L x) (preconditionedLinear_commutes_parameters p)
  have hA := congrArg (fun L : Family →L[ℂ] Family => L (x-familyDropConstant x))
    (regeneratedInverse_commutes_parameters p)
  simp only [ContinuousLinearMap.comp_apply,parameterShift,mulRightCLM_apply] at hL hA
  rw [normalized_cut,normalized_cut,hL,drop_parameter,←sub_mul,hA,add_mul]

theorem normalized_mul_parameter (x : Family) (b : parameterRing) :
    normalizedPreconditioner (x*(b:Family)) = normalizedPreconditioner x*(b:Family) :=
  preserve_parameter_products normalizedPreconditioner normalized_parameter _ _ b.property.2

private theorem project_parameter (p : ℤ×ℤ) (j : ℤ) (x : Family) :
    projectRow j (x*familyAtom (0,p)) = projectRow j x*familyAtom (0,p) := by
  have h : (projectRow j).comp (parameterShift p) = (parameterShift p).comp (projectRow j) := by
    apply continuousLinearMap_ext
    intro n
    simp only [ContinuousLinearMap.comp_apply,parameterShift,mulRightCLM_apply,single_mul_single,mul_one]
    -- Compare the selected low spatial mode before shifting the parameter.
    have hh (n : Grid) : projectRow j (familyAtom n) =
         if n.1=j then familyAtom (0,n.2) else 0 := by
      apply ext_toRealSeq
      funext k
      rw [projectRow_coeff,toRealSeq_single]
      by_cases h : n.1=j
      · rw [ite_eq_left h,toRealSeq_single]
        by_cases hk : k.1=0
        · rw [ite_eq_left hk]
          have hh : (j,k.2)=n ↔ k=(0,n.2) := by
            constructor
            · intro hq
              exact Prod.ext hk (@congrArg Grid (ℤ×ℤ) (j,k.2) n Prod.snd hq)
            · intro hq
              exact Prod.ext h.symm (@congrArg Grid (ℤ×ℤ) k (0,n.2) Prod.snd hq)
          simp only [hh]
        · rw [ite_eq_right hk,ite_eq_right (fun he => hk (congrArg Prod.fst he))]
      · rw [ite_eq_right h]
        simp only [toRealSeq_zero,Pi.zero_apply]
        have ht : (j,k.2)≠n := fun he=> h ((congrArg Prod.fst he).symm)
        simp only [ht,ite_false,ite_self]
    rw [hh,hh,Prod.fst_add,add_zero]
    by_cases hm : n.1=j
    · simp only [hm,ite_true,single_mul_single,mul_one,Prod.snd_add,Prod.mk_add_mk,zero_add]
    · rw [ite_eq_right hm,ite_eq_right hm,zero_mul]
  exact congrArg (fun L : Family →L[ℂ] Family => L x) h

theorem project_mul_parameter (j : ℤ) (x : Family) (b : parameterRing) :
    projectRow j (x*(b:Family)) = projectRow j x*(b:Family) :=
  preserve_parameter_products (projectRow j) (fun p v=>project_parameter p j v) _ _ b.property.2

theorem snapped_mul_parameter (x b : Family) (hb : SpatialBand 0 b) :
    snappedInverse (x*b) = snappedInverse x*b :=
  preserve_parameter_products snappedInverse snappedInverse_parameterShift_apply _ _ hb

def parameterScale (b : parameterRing) (x : CosineCoefficients) : CosineCoefficients :=
  ⟨(x:Family)*(b:Family),cosine_mem ((cosine_state x).mul b.property.1)⟩

theorem read_parameterScale (b : parameterRing) (x : CosineCoefficients) :
    cosineHeadRead (parameterScale b x) = b • cosineHeadRead x := by
  funext j
  apply Subtype.ext
  change projectRow (j.val:ℤ) ((x:Family)*(b:Family)) =
    (b:Family)*projectRow (j.val:ℤ) (x:Family)
  rw [project_mul_parameter,mul_comm]

theorem write_parameterScale (b : parameterRing) (r : ParameterRows) :
    cosineHeadWrite (b • r) = parameterScale b (cosineHeadWrite r) := by
  apply Subtype.ext
  change assembleRows 20 (rowFamily (b • r)) = assembleRows 20 (rowFamily r)*(b:Family)
  unfold assembleRows
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j<21 := Finset.mem_range.mp hj
  rw [rowFamily,dite_eq_left hj',rowFamily,dite_eq_left hj',mul_assoc]
  congr 1
  change (b:Family)*(r ⟨j,hj'⟩:Family) = (r ⟨j,hj'⟩:Family)*(b:Family)
  rw [mul_comm]

theorem normalized_parameterScale (b : parameterRing) (x : CosineCoefficients) :
    cosineNormalizedPreconditioner (parameterScale b x) =
      parameterScale b (cosineNormalizedPreconditioner x) := by
  apply Subtype.ext
  exact normalized_mul_parameter _ _

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
