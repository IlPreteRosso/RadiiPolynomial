import RadiiPolynomial.Examples.Marchal.Proof.Center.PrimitiveNorm

/-! Exact regenerated coordinate ceilings on the radius-one-millionth ball. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix BigOperators

def coordinateCeiling (i : Fin 10) : ℚ :=
  (![(1525:ℚ),1,1,1074,1131,1182,2299,2553,1448,2175] i)/1000

theorem coordinateCeiling_check :
    ∀ i : Fin 10, actualCenterCost i+1/10^6 ≤ coordinateCeiling i := by native_decide

noncomputable section

theorem norm_center_at_cost (j : Fin 10) : ‖regenerated j‖ ≤ (actualCenterCost j:ℝ) := by
  rw [regenerated_synthesis,rectangle,actualCenterCost]
  simp only [show 2*(20:ℕ)+1=41 by decide,Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  let p := signedIndex (band j.val) 20 a b
  let z := center j.val p.1 p.2
  change ‖(single p (nominal j p) : Family)‖ ≤
    (↑((11/10:ℚ)^p.1.natAbs*(z.1.natAbs+z.2.natAbs)/(scaleNat:ℚ)):ℝ)
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖nominal j p‖ * ((11/10:ℝ)^p.1.natAbs*1) ≤ _
  rw [mul_one, nominal, norm_mul,norm_inv,show ‖(scaleNat:ℂ)‖=(scaleNat:ℝ) by simp]
  push_cast
  have hp : 0 ≤ (11/10:ℝ)^p.1.natAbs := by positivity
  have hs : 0 ≤ (scaleNat:ℝ)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_gauss_le z.1 z.2) hs) hp).trans ?_
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem coordinate_le_sum (x : Ambient) (j : Fin 10) : ‖x j‖≤‖x‖ := by
  rw [sumNorm]
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem ceiling_apply (x : Ambient) (hx : ‖x-regeneratedAmbient‖ ≤ 1/10^6) (j : Fin 10) :
    ‖x j‖≤(coordinateCeiling j:ℝ) := by
  have cap : (((actualCenterCost j + 1/10^6):ℚ):ℝ) ≤ (coordinateCeiling j:ℝ) :=
    Rat.cast_le.mpr (coordinateCeiling_check j)
  push_cast at cap
  have hdiff : ‖x j - regenerated j‖≤1/10^6 :=
    (coordinate_le_sum (x-regeneratedAmbient) j).trans hx
  calc
    _ ≤ ‖x j-regenerated j‖+‖regenerated j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x j-regenerated j) (regenerated j)
    _ ≤ 1/10^6+(actualCenterCost j:ℝ) := add_le_add hdiff (norm_center_at_cost j)
    _ = (actualCenterCost j:ℝ)+1/10^6 := by ring
    _ ≤ _ := cap

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
