import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FarAnalytic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnNumerator

/-! The finite group costs bound every far atom of the rounded
ambient defect, with the principal high derivative removed exactly. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def catalogueFarCost (j : Fin 10) : ℚ :=
  ∑ q : Fin groupCount, if inputRow (catalogue q).factor=some j
    then farGroupCostQ (catalogue q) else 0

theorem finiteDeriv_far_zero (k n : ℤ) (c : ℂ) (hk : 140<k.natAbs) :
    finiteDeriv (single (k,n) c)=0 := by
  rw [finiteDeriv,diagCLM_single]
  have h : ¬k.natAbs ≤ 70 := by omega
  change (single (k,n) (derivSymbol k*c) : Family)=0
  rw [derivSymbol,ite_eq_right h,zero_mul,single_smul,zero_smul]

theorem truncation_far_atom (i j : Fin 10) (k n : ℤ) (hk : 140<k.natAbs) :
    truncationCLM i (injectL j (single (k,n) 1))=0 := by
  rw [truncation_by_source,project_inject]
  by_cases hi : 3 ≤ i.val
  · rw [ite_eq_left hi]
    split_ifs
    · exact finiteDeriv_far_zero k n 1 hk
    · exact map_zero _
  · rw [ite_eq_right hi]

theorem high_far_atom (j : Fin 10) (hj : 3 ≤ j.val) (k n : ℤ) (hk : 140<k.natAbs) :
    highCLM (injectL j (single (k,n) 1))=injectL j (single (k,n) 1) := by
  ext i
  rw [highCLM_apply]
  change (if i.val<3 then (0:Family) else highProject (rowProject i (injectL j (single (k,n) 1)))) =
    rowProject i (injectL j (single (k,n) 1))
  rw [project_inject]
  by_cases h : i=j
  · subst i
    have hj' : ¬j.val<3 := not_lt_of_ge hj
    have hk' : 70<k.natAbs := by omega
    simp only [ite_true,hj',ite_false,highProject,diagCLM_single,hk',one_mul]
  · simp [h]

theorem rounded_far_raw (j : Fin 10) (k n : ℤ) (hk : 140<k.natAbs) :
    roundedRawDerivative (injectL j (single (k,n) 1)) =
      ∑ q : Fin groupCount, catalogueAction j (single (k,n) 1) q := by
  rw [← grouped_derivative_ambient]
  ext i
  rw [roundedRawDerivative,gatherRows_apply,gatherRows_apply,add_apply,truncation_far_atom i j k n hk,zero_add]

theorem rounded_far_defect (j : Fin 10) (hj : 3 ≤ j.val) (k n : ℤ) (hk : 140<k.natAbs)
    (hCost : catalogueFarCost j≤13/40) :
    ‖roundedDefect (injectL j (single (k,n) 1))‖ ≤ (13/40:ℝ)*timeWeight k := by
  rw [roundedDefect,sub_apply,ContinuousLinearMap.id_apply,roundedStepDerivative,add_apply,
    high_far_atom j hj k n hk,ContinuousLinearMap.comp_apply,
    show ∀ a b : Ambient, a-(a+b)= -b by intros; abel, norm_neg,
    rounded_far_raw j k n hk,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hbound (q : Fin groupCount) :
     ‖sourceReturn (catalogueAction j (single (k,n) 1) q)‖ ≤
       farCostSelected j (catalogue q)*timeWeight k := by
    rw [catalogueAction]
    exact far_mode_return (catalogue q) (catalogue_geometry q) (catalogue_modes q)
      (catalogue_atZero q) (catalogue_average q) j k n hk
  refine (Finset.sum_le_sum (fun q _ => hbound q)).trans ?_
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (PosWeight.weight_nonneg _)
  have hq : Rat.cast (K := ℝ) (catalogueFarCost j) ≤ Rat.cast (K := ℝ) (13/40:ℚ) :=
    Rat.cast_le.mpr hCost
  have hCast : (catalogueFarCost j:ℝ)=∑ q : Fin groupCount, farCostSelected j (catalogue q) := by
    unfold catalogueFarCost
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold farCostSelected
    split_ifs <;> simp [farGroupCostQ_cast]
  rw [←hCast]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using hq

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
