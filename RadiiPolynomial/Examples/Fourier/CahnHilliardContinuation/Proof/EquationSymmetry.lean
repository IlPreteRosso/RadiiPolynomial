import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.InverseSymmetry
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FrequencyRounding
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.ConcreteReduction

/-! Preservation of the actual complete cosine state by the decoded
preconditioned equation, derivative, and normalized residual. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem cos_of_nat (m : ℕ) : CosineFamily (m:Family) := by
  apply (cosine_iff_fixed _).mpr
  simp only [map_natCast,eq_self,and_self]

theorem dropConstant_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (familyDropConstant x) := by
  apply diag_cosine
  · intro n; simp [Function.comp_apply,dropConstant,neg_eq_zero]
  · intro n; rfl
  · intro n; rfl
  · intro n; simp [Function.comp_apply,dropConstant]; split_ifs <;> simp
  · exact h

theorem inverseLap_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (familyLapRescale x) := by
  apply diag_cosine
  · intro n
    change lapRescale (-n.1)=lapRescale n.1
    simp [lapRescale,lap,pow_two,mul_comm]
  · intro n; rfl
  · intro n; rfl
  · intro n
    change (lapRescale n.1).im = 0
    unfold lapRescale
    split_ifs with h₀
    · simp
    · unfold lap
      rw [←Complex.ofReal_inv,Complex.ofReal_im]
  · exact h

private theorem reaction_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (chartBeta*(x-x^3-chartC)) :=
  chartBeta_cosine.mul (((h.sub (h.pow 3)).sub chartC_cosine))

theorem chartResidual_cosine {x : Family} (hx : CosineFamily x) :
    CosineFamily (chartResidual x) :=
  (dropConstant_cosine hx).add (inverseLap_cosine (reaction_cosine hx))

private def tailIdSymbol (n : Grid) : ℂ := if 20<n.1.natAbs then 1 else 0
private def tailId : Family →L[ℂ] Family :=
  diagCLM tailIdSymbol 1 (fun n => by unfold tailIdSymbol; split_ifs <;> simp)

private theorem tailId_cosine {x : Family} (h : CosineFamily x) : CosineFamily (tailId x) := by
  apply diag_cosine
  · intro n; simp [tailIdSymbol]
  · intro n; rfl
  · intro n; rfl
  · intro n; unfold tailIdSymbol; split_ifs <;> simp
  · exact h

private theorem boundedLaplacian_cosine (p : ℝ) {x : Family} (h : CosineFamily x) :
    CosineFamily (boundedLaplacian p x) := by
  constructor
  · intro n
    rw [boundedLaplacian_coeff,boundedLaplacian_coeff,h.spatial]
    simp [Int.natAbs_neg,neg_mul]
  · intro n; rw [boundedLaplacian_coeff,boundedLaplacian_coeff,h.param₁]
  · intro n; rw [boundedLaplacian_coeff,boundedLaplacian_coeff,h.param₂]
  · intro n
    rw [boundedLaplacian_coeff]
    split_ifs
    · simp only [pow_two,Complex.mul_im,Complex.ofReal_im,Complex.neg_im,h.real,
        mul_zero,zero_mul,add_zero,neg_zero]
    · simp

private theorem lapZeroSel_atom (n : Grid) :
    tailId (familyAtom n) =
      if 20<n.1.natAbs then familyAtom n else 0 := by
  rw [tailId,diagCLM_single,mul_one,tailIdSymbol]
  split_ifs
  · rfl
  · rw [single_smul,zero_smul]

private theorem boundedLaplacian_atom (n : Grid) :
    boundedLaplacian (Real.pi^2) (familyAtom n) =
      if n.1.natAbs ≤ 20 then lap n.1 • familyAtom n else 0 := by
  apply ext_toRealSeq
  funext k
  rw [boundedLaplacian_coeff,toRealSeq_single]
  by_cases hk : k=n
  · subst k
    rw [ite_eq_left rfl,mul_one]
    by_cases h : n.1.natAbs≤20
    · rw [ite_eq_left h,ite_eq_left h,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,
        toRealSeq_single,ite_eq_left rfl,mul_one]
      simp only [lap,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_mul]
      ring
    · rw [ite_eq_right h,ite_eq_right h,mul_zero,toRealSeq_zero,Pi.zero_apply]
  · rw [ite_eq_right hk,mul_zero]
    by_cases h : n.1.natAbs≤20
    · rw [ite_eq_left h,toRealSeq_smul,Pi.smul_apply,toRealSeq_single,ite_eq_right hk,smul_zero]
    · rw [ite_eq_right h,toRealSeq_zero,Pi.zero_apply]

theorem linear_head_tail :
    preconditionedLinear = regeneratedInverse.comp (boundedLaplacian (Real.pi^2)) + tailId := by
  apply continuousLinearMap_ext
  intro n
  by_cases h : n.1.natAbs ≤ 20
  · rw [preconditionedLinear_head n h,add_apply,ContinuousLinearMap.comp_apply,
      boundedLaplacian_atom,ite_eq_left h,lapZeroSel_atom,ite_eq_right (not_lt_of_ge h),
      add_zero,map_smul]
  · have hh : 20<n.1.natAbs := lt_of_not_ge h
    rw [preconditionedLinear_high _ hh,add_apply,ContinuousLinearMap.comp_apply,
      boundedLaplacian_atom,ite_eq_right h,lapZeroSel_atom,ite_eq_left hh,map_zero,zero_add]

theorem tailLinear_coeff (x : Family) (n : Grid) :
    toRealSeq ((preconditionedLinear - regeneratedInverse.comp (boundedLaplacian (Real.pi^2))) x) n =
      if 20<n.1.natAbs then toRealSeq x n else 0 := by
  rw [linear_head_tail,add_sub_cancel_left,tailId,toRealSeq_diagCLM,tailIdSymbol]
  split_ifs <;> simp

theorem preconditionedLinear_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (preconditionedLinear x) := by
  rw [linear_head_tail,add_apply,ContinuousLinearMap.comp_apply]
  exact (regeneratedInverse_cosine (boundedLaplacian_cosine _ h)).add (tailId_cosine h)

theorem preconditionedG_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (preconditionedG x) :=
  (preconditionedLinear_cosine h).add (regeneratedInverse_cosine (reaction_cosine h))

theorem preconditionedDG_cosine {x v : Family} (h : CosineFamily x) (hv : CosineFamily v) :
    CosineFamily (preconditionedDG x v) := by
  have hB := chartBeta_cosine.mul (CosineFamily.one.sub ((cos_of_nat 3).mul (h.pow 2)))
  exact (preconditionedLinear_cosine hv).add (regeneratedInverse_cosine (hB.mul hv))

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
