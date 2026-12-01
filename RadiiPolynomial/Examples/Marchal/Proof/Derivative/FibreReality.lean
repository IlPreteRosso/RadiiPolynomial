import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RealizedReality
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterFibreReadback

/-! Reality passes through the parameter slice to conjugate
symmetry of the retained Fourier coefficients. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped ComplexConjugate

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem scalarRealization_insert_parameter (θ : ℝ) (v : Parameters) :
    scalarRealization θ 0 (timeInsert 0 v)=parameterValue θ v := by
  let L : Parameters→L[ℂ]ℂ :=
    (scalarRealization θ 0).toContinuousLinearMap.comp (timeInsert 0)
  have h : L=parameterValue θ := by
    apply continuousLinearMap_ext
    intro n
    change scalarRealization θ 0 (timeInsert 0 (paramAtom n))=parameterValue θ (paramAtom n)
    rw [show timeInsert 0 (paramAtom n)=single (0,n) (1:ℂ) by simp [timeInsert,paramAtom],
      scalarRealization_atom]
    unfold paramAtom
    rw [parameterValue_single]
    simp [phase]
  exact DFunLike.congr_fun h v

theorem slice_coeff_reality (θ : ℝ) (x : Family) (hx : familyConj x=x) (k : ℤ) :
    toRealSeq (partialEval θ x) (-k)=starRingEnd ℂ (toRealSeq (partialEval θ x) k) := by
  rw [partialEval_coefficient,partialEval_coefficient,
    ←scalarRealization_insert_parameter,←scalarRealization_insert_parameter]
  have h : familyConj (timeInsert 0 (selectTime k x))=
      timeInsert 0 (selectTime (-k) x) := by
    apply ext_toRealSeq
    funext p
    rcases p with ⟨l,n⟩
    rw [familyConj_coeff,timeInsert_coeff,timeInsert_coeff]
    by_cases hl : l=0
    · subst l
      rw [show -((0,n) : ℤ×ℤ)=(0,-n) by exact Prod.ext (neg_zero : -(0:ℤ)=0) rfl]
      change starRingEnd ℂ (if (0:ℤ)=0 then toRealSeq (selectTime k x) (-n) else 0)=
        if (0:ℤ)=0 then toRealSeq (selectTime (-k) x) n else 0
      simp only [ite_true,selectTime_coeff]
      have hh := congrArg (fun f : Family => toRealSeq f (-k,n)) hx
      rw [familyConj_coeff] at hh
      rw [show -(-k,n)=(k,-n) by exact Prod.ext (neg_neg _) rfl] at hh
      exact hh
    · change starRingEnd ℂ (if -l=0 then toRealSeq (selectTime k x) (-n) else 0)=
        if l=0 then toRealSeq (selectTime (-k) x) n else 0
      simp [hl]
  rw [←h,scalarRealization_conj]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
