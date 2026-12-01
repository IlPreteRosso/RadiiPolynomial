import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreGraphRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParameterDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! Restricting to finite parameter degree makes the difference of
two Chebyshev evaluations Lipschitz in the real parameter. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem cheb_real_lipschitz (n : ℤ) (s r : ℝ)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) (hr : r ∈ Set.Icc (-1:ℝ) 1) :
    |(T ℝ n).eval s - (T ℝ n).eval r| ≤ (n.natAbs:ℝ)^2 * |s-r| := by
  let p := T ℝ n
  have hD (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      HasDerivWithinAt (fun t => p.eval t) (p.derivative.eval t) (Set.Icc (-1:ℝ) 1) t :=
    p.hasDerivWithinAt t _
  have hB (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ‖p.derivative.eval t‖ ≤ (n.natAbs:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    have h := abs_iterate_derivative_T_real_le n 1 (abs_le.mpr ht)
    simp only [Function.iterate_one,derivative_T_eval_one] at h
    have hsq : (n:ℝ)^2=(n.natAbs:ℝ)^2 := by
      rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    simpa only [p,hsq] using h
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB hr hs

theorem phase_cheb_average (θ : ℝ) (k : ℤ) :
    (phase θ k+phase θ (-k))/2=((T ℝ k).eval (Real.cos θ):ℝ) := by
  rw [T_real_cos,Complex.ofReal_cos]
  unfold phase Complex.cos
  push_cast
  rw [show -(k:ℂ)*(θ:ℂ)*Complex.I= -((k:ℂ)*(θ:ℂ)*Complex.I) by ring]
  ring

def chebDifference (N : ℕ) (s r : ℝ) (p : ℤ×ℤ) : FourierL1 sourceWeight :=
  if p.2.natAbs≤N then single p.1 (((T ℝ p.2).eval s-(T ℝ p.2).eval r:ℝ):ℂ) else 0

theorem chebDifference_norm (N : ℕ) (s r : ℝ)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) (hr : r ∈ Set.Icc (-1:ℝ) 1) (p : ℤ×ℤ) :
    ‖chebDifference N s r p‖ ≤ (N:ℝ)^2*|s-r| *
      FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  change ‖chebDifference N s r p‖≤(N:ℝ)^2*|s-r| * (timeWeight p.1*1)
  unfold chebDifference
  split_ifs with hp
  · rw [norm_single,WeightedScalar.fiberTrivialization_weight,Complex.norm_real,Real.norm_eq_abs,mul_one]
    refine mul_le_mul_of_nonneg_right ((cheb_real_lipschitz p.2 s r hs hr).trans ?_)
      (PosWeight.weight_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) _) (abs_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (mul_nonneg (PosWeight.weight_nonneg _) zero_le_one)

theorem partialEval_parameter_lipschitz (N : ℕ) (θ ψ : ℝ) (f : Family)
    (hDegree : parameterDegree N f) (hEven : reflectParameter f=f) :
    ‖partialEval θ f-partialEval ψ f‖≤(N:ℝ)^2*|Real.cos θ-Real.cos ψ| * ‖f‖ := by
  let s := Real.cos θ
  let r := Real.cos ψ
  let D : Family→L[ℂ] FourierL1 sourceWeight :=
    liftCLM (chebDifference N s r) ((N:ℝ)^2*|s-r|)
      (chebDifference_norm N s r ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
        ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  let P : Family→L[ℂ]Family :=
    diagCLM (fun p => if p.2.natAbs≤N then 1 else 0) 1 (by intro p; split_ifs <;> simp)
  let L : Family→L[ℂ] FourierL1 sourceWeight := partialEval θ-partialEval ψ
  have hMap : D = (2:ℂ)⁻¹ • L.comp (P + reflectParameter.toContinuousLinearMap.comp P) := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change D (single (k,n) 1)=(2:ℂ)⁻¹ • L (P (single (k,n) 1)+reflectParameter (P (single (k,n) 1)))
    rw [show D (single (k,n) 1)=chebDifference N s r (k,n) by
      unfold D; rw [liftCLM_single,one_smul]]
    have hProj : P (single (k,n) 1)=if n.natAbs≤N then single (k,n) 1 else 0 := by
      unfold P
      rw [diagCLM_single,mul_one]
      split_ifs
      · rfl
      · rw [single_smul,zero_smul]
    rw [hProj]
    unfold chebDifference
    change (if n.natAbs≤N then _ else _)=_
    split_ifs
    · rw [show reflectParameter (single (k,n) 1)=single (k,-n) (1:ℂ) by
        rw [reflectParameter,autMap_single]
        rfl]
      unfold L
      simp only [sub_apply,map_add,partialEval_atom]
      apply ext_toRealSeq
      funext m
      simp only [toRealSeq_smul,toRealSeq_add,toRealSeq_sub,Pi.smul_apply,
        Pi.add_apply,Pi.sub_apply,toRealSeq_single,smul_eq_mul]
      split_ifs
      · dsimp [s,r]
        rw [Complex.ofReal_sub,←phase_cheb_average θ n,←phase_cheb_average ψ n]
        ring
      · simp
    · simp
  have hP : P f=f := by
    apply ext_toRealSeq
    funext p
    unfold P
    rw [toRealSeq_diagCLM]
    split_ifs with hp
    · rw [one_mul]
    · rw [hDegree p (by omega),mul_zero]
  have he : D f=partialEval θ f-partialEval ψ f := by
    rw [hMap]
    change (2:ℂ)⁻¹ • L (P f+reflectParameter (P f))=_
    rw [hP,hEven,←two_smul ℂ,map_smul,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
    rfl
  rw [←he]
  exact norm_liftCLM_apply_le _ _ _ _

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
