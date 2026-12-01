import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridBounds
import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail

/-! Coefficient variation on the real parameter interval. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def distanceModeSlope (k : Fin 71) : ℝ := (distanceModeSlopeNat k:ℝ)/(scaleNat:ℝ)

private theorem abs_power_difference (s r : ℝ) (m : ℕ)
    (hs : |s| ≤ 1) (hr : |r| ≤ 1) :
    |s^m-r^m| ≤ (m:ℝ)*|s-r| := by
  have h := abs_pow_sub_pow_le (a := s) (b := r) (n := m)
  refine h.trans ?_
  have hp : max |s| |r|^(m-1) ≤ 1 := by
    apply pow_le_one₀
    · exact (abs_nonneg s).trans (le_max_left _ _)
    · exact max_le hs hr
  calc
    _ ≤ (|s-r| * (m:ℝ))*1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem distancePoly_lip (k : Fin 71) (s r : ℝ) (hs : |s| ≤ 1) (hr : |r| ≤ 1) :
    ‖distancePoly k s-distancePoly k r‖ ≤ distanceModeSlope k*|s-r| := by
  have hS : (0:ℝ)<scaleNat := by norm_num [scaleNat]
  unfold distancePoly distanceModeSlope distanceModeSlopeNat
  rw [←Finset.sum_sub_distrib,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  let p : ℤ×ℤ := (distanceMonomials[k.val]!)[m.val]!
  change ‖gaussianValue p/(scaleNat:ℂ)*(s:ℂ)^m.val-
    gaussianValue p/(scaleNat:ℂ)*(r:ℂ)^m.val‖ ≤ _
  rw [←mul_sub,norm_mul,norm_div,show ‖(scaleNat:ℂ)‖=(scaleNat:ℝ) by simp]
  have hPow : ‖(s:ℂ)^m.val-(r:ℂ)^m.val‖ ≤ (m.val:ℝ)*|s-r| := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_power_difference s r m.val hs hr
  have hEntry : ‖gaussianValue p‖/(scaleNat:ℝ) ≤
      ((p.1.natAbs:ℝ)+(p.2.natAbs:ℝ))/(scaleNat:ℝ) :=
    div_le_div_of_nonneg_right (norm_gauss_le p.1 p.2) hS.le
  refine (mul_le_mul hEntry hPow (norm_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem distanceModeSlope_total :
    distanceModeSlope 0+2*(∑ k ∈ distanceTimeModes,distanceModeSlope k)<34/25 := by
  have hS : (0:ℝ)<scaleNat := by norm_num [scaleNat]
  let a : ℕ := distanceModeSlopeNat 0
  let b : ℕ := ∑ k ∈ distanceTimeModes, distanceModeSlopeNat k
  have hI : (25:ℝ)*((a:ℝ)+2*(b:ℝ))<34*(scaleNat:ℝ) := by
    exact_mod_cast distance_slope_sum_check
  change (a:ℝ)/(scaleNat:ℝ) + 2*(∑ k ∈ distanceTimeModes,
    (distanceModeSlopeNat k:ℝ)/(scaleNat:ℝ)) <_
  rw [←Finset.sum_div,←Nat.cast_sum]
  change (a:ℝ)/(scaleNat:ℝ)+2*((b:ℝ)/(scaleNat:ℝ)) <_
  calc
    _ = ((a:ℝ)+2*(b:ℝ))/(scaleNat:ℝ) := by ring
    _ < 34/25 := (div_lt_iff₀ hS).mpr (by linarith)

theorem distanceLower_lip (s r : ℝ) (hs : |s|≤1) (hr : |r|≤1) :
    |distanceLower s-distanceLower r|≤(34/25:ℝ)*|s-r| := by
  let f : Fin 71 → ℝ := fun k => ‖distancePoly k s‖-‖distancePoly k r‖
  have h0 := (Complex.abs_re_le_norm (distancePoly 0 s-distancePoly 0 r)).trans
    (distancePoly_lip 0 s r hs hr)
  rw [Complex.sub_re] at h0
  have h1 (k : Fin 71) : ‖f k‖≤distanceModeSlope k*|s-r| := by
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (distancePoly_lip k s r hs hr)
  have hs' : ‖∑ k ∈ distanceTimeModes,f k‖≤
      (∑ k ∈ distanceTimeModes,distanceModeSlope k)*|s-r| := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h1 k)
  have hEq : distanceLower s-distanceLower r =
      ((distancePoly 0 s).re-(distancePoly 0 r).re)-
        2*(∑ k ∈ distanceTimeModes,f k) := by
    unfold distanceLower f
    rw [Finset.sum_sub_distrib]
    ring
  rw [hEq,←Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  have h0' : ‖(distancePoly 0 s).re-(distancePoly 0 r).re‖≤distanceModeSlope 0*|s-r| := by
    simpa only [Real.norm_eq_abs] using h0
  have hT : ‖(2:ℝ)*(∑ k ∈ distanceTimeModes,f k)‖≤
      2*((∑ k ∈ distanceTimeModes,distanceModeSlope k)*|s-r|) := by
    rw [norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
    exact mul_le_mul_of_nonneg_left hs' (by norm_num)
  refine (add_le_add h0' hT).trans ?_
  rw [show distanceModeSlope 0*|s-r|+
        2*((∑ k ∈ distanceTimeModes,distanceModeSlope k)*|s-r|)=
      (distanceModeSlope 0+2*(∑ k ∈ distanceTimeModes,distanceModeSlope k))*|s-r| by ring]
  exact mul_le_mul_of_nonneg_right distanceModeSlope_total.le (abs_nonneg _)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
