import Mathlib.RingTheory.FiniteType
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ParameterAction

/-! Detection for the actual normalized preconditioner by its finite
free spatial head over the parameter coefficient ring. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
set_option maxRecDepth 4096

private theorem drop_atom (n : Grid) :
    familyDropConstant (familyAtom n) = dropConstant n.1 • familyAtom n := by
  rw [familyDropConstant,diagCLM_single,Function.comp_apply,mul_one,single_smul]

private theorem c_tail_atom (n : Grid) (hn : 20<n.1.natAbs) :
    normalizedPreconditioner (familyAtom n) = familyAtom n := by
  have h0 : n.1≠0 := by intro h; simp [h] at hn
  rw [normalized_cut,preconditionedLinear_high _ hn,drop_atom,dropConstant,
    ite_eq_right h0,one_smul,sub_self,map_zero,add_zero]

private theorem c_tail (x : Family) (hx : ∀ n : Grid, n.1.natAbs≤20 → toRealSeq x n=0) :
    normalizedPreconditioner x = x := by
  conv_lhs => rw [← (hasSum_single_mapCLM normalizedPreconditioner x).tsum_eq]
  conv_rhs => rw [← (hasSum_single x).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : n.1.natAbs≤20
  · rw [hx _ hn,single_smul,zero_smul,map_zero]
  · rw [single_smul,map_smul,c_tail_atom n (lt_of_not_ge hn)]

private theorem a_head_atom (n : Grid) (hn : n.1.natAbs≤20) :
    SpatialBand 20 (regeneratedInverse (familyAtom n)) := by
  intro k hk
  rw [originalInverse_atom,ite_eq_left hn,toRealSeq_mul_single,mul_one,originalInverseColumn_coeff]
  apply ite_eq_right
  intro hx
  simp only [modeBox,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,sub_zero] at hx
  have h : ((k.1.natAbs : ℕ):ℤ)≤20 := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr hx.1
  omega

private theorem c_head_atom (n : Grid) (hn : n.1.natAbs≤20) :
    SpatialBand 20 (normalizedPreconditioner (familyAtom n)) := by
  rw [normalized_cut,preconditionedLinear_head _ hn,drop_atom,dropConstant]
  by_cases h : n.1=0
  · rw [ite_eq_left h,zero_smul,sub_zero]
    exact ((a_head_atom n hn).smul (lap n.1)).add (a_head_atom n hn)
  · rw [ite_eq_right h,one_smul,sub_self,map_zero,add_zero]
    exact (a_head_atom n hn).smul (lap n.1)

private theorem c_head (x : Family) (hx : SpatialBand 20 x) :
    SpatialBand 20 (normalizedPreconditioner x) := by
  intro k hk
  let c : Family →L[ℂ] ℂ := coeffCLM k
  have hs := (hasSum_single_mapCLM normalizedPreconditioner x).mapL c
  change c (normalizedPreconditioner x)=0
  rw [←hs.tsum_eq]
  have h (n : Grid) : c (normalizedPreconditioner (single n (toRealSeq x n)))=0 := by
    by_cases hn : n.1.natAbs≤20
    · rw [single_smul,map_smul,map_smul,coeffCLM_apply,c_head_atom _ hn _ hk,smul_zero]
    · rw [hx _ (lt_of_not_ge hn),single_smul,zero_smul,map_zero,map_zero]
  simp_rw [h,tsum_zero]

private def P (x : CosineCoefficients) : CosineCoefficients :=
  cosineHeadWrite (cosineHeadRead x)

private theorem headBand (x : CosineCoefficients) : SpatialBand 20 (P x : Family) := by
  rintro ⟨k,n,m⟩ hk
  exact (cosineHead_project_coeff x k n m).trans (ite_eq_right (not_le_of_gt hk))

private theorem tail_noHead (x : CosineCoefficients) (n : Grid) (hn : n.1.natAbs≤20) :
    toRealSeq ((x:Family)-(P x:Family)) n = 0 := by
  rcases n with ⟨k,n,m⟩
  rw [toRealSeq_sub,Pi.sub_apply]
  change _ - toRealSeq (cosineHeadWrite (cosineHeadRead x) : Family) (k,n,m)=_
  rw [cosineHead_project_coeff,ite_eq_left hn,sub_self]

private theorem P_fixes_head (x : CosineCoefficients) (h : SpatialBand 20 (x:Family)) : P x=x := by
  apply Subtype.ext
  apply ext_toRealSeq
  funext z
  rcases z with ⟨k,n,m⟩
  change toRealSeq (cosineHeadWrite (cosineHeadRead x) : Family) (k,n,m) = _
  rw [cosineHead_project_coeff]
  by_cases hk : k.natAbs≤20
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk,h _ (lt_of_not_ge hk)]

def normalizedHeadMatrix : ParameterRows →ₗ[parameterRing] ParameterRows where
  toFun r := cosineHeadRead (cosineNormalizedPreconditioner (cosineHeadWrite r))
  map_add' x y := by simp only [map_add]
  map_smul' b x := by
    rw [write_parameterScale,normalized_parameterScale,read_parameterScale]
    rfl

private theorem normalized_head_split (x : CosineCoefficients) :
    cosineNormalizedPreconditioner x =
      cosineHeadWrite (normalizedHeadMatrix (cosineHeadRead x)) + (x-P x) := by
  have hp := P_fixes_head (cosineNormalizedPreconditioner (P x)) (c_head _ (headBand x))
  have ht : cosineNormalizedPreconditioner (x-P x)=x-P x := by
    apply Subtype.ext
    exact c_tail _ (tail_noHead x)
  have hhead : cosineHeadWrite (normalizedHeadMatrix (cosineHeadRead x)) =
      cosineNormalizedPreconditioner (P x) := hp
  rw [hhead,←ht,←map_add,add_sub_cancel]

private theorem read_normalized_head (x : CosineCoefficients) :
    cosineHeadRead (cosineNormalizedPreconditioner x) = normalizedHeadMatrix (cosineHeadRead x) := by
  rw [normalized_head_split,map_add,cosineHead_read_write,map_sub]
  change _ + (cosineHeadRead x-cosineHeadRead (cosineHeadWrite (cosineHeadRead x)))=_
  rw [cosineHead_read_write,sub_self,add_zero]

set_option maxRecDepth 4096 in
theorem normalized_injective_of_defect
    (hZ : ‖ContinuousLinearMap.id ℝ CosineCoefficients -
      restrictDG actualCosineDG cosineCenter‖ ≤ derivativeDefectBound) :
    Function.Injective cosineNormalizedPreconditioner := by
  have hSurj := normalized_surjective_of_defect hZ
  have hHeadSurj : Function.Surjective normalizedHeadMatrix := by
    intro r
    obtain ⟨x,hx⟩ := hSurj (cosineHeadWrite r)
    exact ⟨cosineHeadRead x,by rw [←read_normalized_head,hx,cosineHead_read_write]⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism normalizedHeadMatrix hHeadSurj
  intro x y he
  have h1 : cosineHeadRead x=cosineHeadRead y := hi (by rw [←read_normalized_head,←read_normalized_head,he])
  have h2 : P x=P y := congrArg cosineHeadWrite h1
  rw [normalized_head_split,normalized_head_split,h1,h2] at he
  exact sub_left_inj.mp (add_left_cancel he)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
