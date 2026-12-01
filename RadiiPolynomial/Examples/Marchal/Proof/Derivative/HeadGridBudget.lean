import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadDataReadback

/-! Exact finite sum of the head-coordinate weights used to combine
the per-row grid errors. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def headWeightTotal : ℕ := ∑ i : Fin activeRows, headWeightNum i.val

theorem headWeightGrid_check :
    headWeightTotal*201*10^8 ≤ 3*headWeightDenom*returnGrid := by native_decide

private theorem ratio_budget (a b c : ℝ) (hb : 0<b) (hc : 0<c)
    (h : a*201*10^8≤3*b*c) : (a/b)*(201/c)≤3/10^8 := by
  have he : (a/b)*(201/c)=(a*201)/(b*c) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  refine (div_le_iff₀ (mul_pos hb hc)).mpr ?_
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<10^8 by norm_num)).mp
  convert h using 1 <;> ring

theorem headWeightGrid_bound :
    (∑ i : Fin activeRows, realHeadWeight i)*(201/(returnGrid:ℝ))≤3/10^8 := by
  have hb : (0:ℝ)<headWeightDenom := by norm_num [headWeightDenom]
  have hc : (0:ℝ)<returnGrid := by norm_num [returnGrid]
  have hWeights : (headWeightTotal:ℝ)=
      (headWeightDenom:ℝ)*(∑ i : Fin activeRows, realHeadWeight i) := by
    unfold headWeightTotal
    simp only [Nat.cast_sum,weightNum_eq,Finset.mul_sum]
  have hCalc : (∑ i : Fin activeRows, realHeadWeight i) =
      (headWeightTotal:ℝ)/(headWeightDenom:ℝ) := by
    rw [hWeights,mul_div_cancel_left₀ _ hb.ne']
  rw [hCalc]
  apply ratio_budget _ _ _ hb hc
  exact_mod_cast headWeightGrid_check

theorem norm_head_error_of_rows (a b : Head)
    (h : ∀ i : Fin activeRows, ‖a i-b i‖ ≤ realHeadWeight i*(201/(returnGrid:ℝ))) :
    ‖a-b‖ ≤ 3/10^8 := by
  rw [sumNorm]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [←Finset.sum_mul]
  exact headWeightGrid_bound

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
