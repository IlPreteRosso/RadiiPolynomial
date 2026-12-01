import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualStrip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform bounds across the strips actually used by the two certificates. -/

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

theorem liftNorm_lower {ν a η : ℝ} (hν : 0 ≤ ν) (h₀ : η ≤ 1-ν*a^2)
    (h₂ : η ≤ ν) {z : ℂ} (hz : |z.im| ≤ a) :
    η*(1+z.re^2) ≤ ‖1+(ν : ℂ)*z^2‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have hm := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  rw [sq_abs] at hm
  have hIm := mul_le_mul_of_nonneg_left hm hν
  have hRe := mul_le_mul_of_nonneg_right h₂ (sq_nonneg z.re)
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, zero_mul, sub_zero]
  nlinarith

private theorem gravity_lift_lower_strip {z : ℂ} (hz : |z.im| ≤ 1/2) :
    (1/4 : ℝ)*(1+z.re^2) ≤ ‖1+(gravityModel.lift : ℂ)*z^2‖ := by
  apply liftNorm_lower (gravity_lift_lower.trans' (by norm_num)) _ gravity_lift_lower hz
  change (1/4 : ℝ) ≤ 1-(4/Real.pi^2)*(1/2)^2
  have hπ : 0 < Real.pi^2 := by positivity
  field_simp
  nlinarith [Real.pi_gt_three]

private theorem capillary_lift_lower_strip {z : ℂ} (hz : |z.im| ≤ 1/4) :
    (3/4 : ℝ)*(1+z.re^2) ≤ ‖1+(capillaryModel.lift : ℂ)*z^2‖ :=
  liftNorm_lower (by norm_num [capillaryModel]) (by norm_num [capillaryModel])
    (by norm_num [capillaryModel]) hz

private theorem gravity_root_norm_strip {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖dispersionRoot 0 z‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [← norm_pow, dispersionRoot_square]
  exact (gravity_dispersionSq_bound hz).trans (by norm_num)

private theorem tanh_norm_quarter_strip {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖Complex.tanh z‖ ≤ 1 := by
  have hc : 0 < ‖Complex.cosh z‖ :=
    norm_pos_iff.2 (cosh_ne_zero_of_strip (hz.trans_lt (by linarith [Real.pi_gt_three])))
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_le_one hc]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_sinh_strip_formula,
    normSq_cosh_strip_formula, Real.cosh_sq]
  have hh := (Real.abs_sin_le_abs (x := z.im)).trans hz
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  nlinarith

private theorem quadratic_norm_capillary {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖1+(3 : ℂ)*z^2‖ ≤ 19/16 + 3*z.re^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hi
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hc : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
  rw [hc]
  nlinarith

private theorem capillary_root_norm_strip {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖dispersionRoot 3 z‖ ≤ 3*Real.sqrt (1+|z.re|) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← norm_pow, dispersionRoot_square, mul_pow, Real.sq_sqrt (by positivity)]
  by_cases hz0 : z = 0
  · subst z
    norm_num [dispersionSq]
  have hsplit : dispersionSq 3 z = dispersionSq 0 z * (1+(3 : ℂ)*z^2) := by
    simp only [dispersionSq, ite_eq_right hz0, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast
    ring
  by_cases hx : |z.re| ≤ 1
  · have h0 := gravity_dispersionSq_bound (show |z.im| ≤ 1/2 from hz.trans (by norm_num))
    have hq : ‖1+(3 : ℂ)*z^2‖ ≤ 67/16 := by
      have hh := pow_le_pow_left₀ (abs_nonneg z.re) hx 2
      rw [sq_abs] at hh
      linarith [quadratic_norm_capillary hz]
    rw [hsplit, norm_mul]
    have h := mul_le_mul h0 hq (norm_nonneg _) (by norm_num : 0 ≤ (10/9 : ℝ))
    nlinarith [abs_nonneg z.re]
  · have hx' : 1 ≤ |z.re| := (lt_of_not_ge hx).le
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [dispersionSq, ite_eq_right hz0, norm_mul, norm_div, ← mul_div_assoc]
    apply (div_le_iff₀ hzn).2
    have hq := quadratic_norm_capillary hz
    have h := (mul_le_mul_of_nonneg_right (tanh_norm_quarter_strip hz) (norm_nonneg (1+(3:ℂ)*z^2))).trans (by simpa using hq)
    have hS : 19/16+3*z.re^2 ≤ (3 : ℝ)^2*(1+|z.re|)*|z.re| := by
      rw [← sq_abs z.re]
      nlinarith [sq_nonneg |z.re|, hx']
    have hM := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z)
      (show 0 ≤ (3 : ℝ)^2*(1+|z.re|) by positivity)
    have h' : ‖Complex.tanh z‖ * ‖1+((3 : ℝ) : ℂ)*z^2‖ ≤ 19/16+3*z.re^2 := by
      push_cast
      exact h
    exact h'.trans (hS.trans hM)

theorem gravity_residual_symbol_norm {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖residualStripSymbol gravityModel z‖ ≤ 8 / (1+z.re^2) := by
  change ‖dispersionRoot 0 z / (1+(gravityModel.lift : ℂ)*z^2)‖ ≤ _
  rw [norm_div]
  have hL := gravity_lift_lower_strip hz
  have hL₀ : 0 < ‖1+(gravityModel.lift : ℂ)*z^2‖ := (by positivity : 0 < (1/4 : ℝ)*(1+z.re^2)).trans_le hL
  calc
    _ ≤ 2 / ‖1+(gravityModel.lift : ℂ)*z^2‖ :=
      div_le_div_of_nonneg_right (gravity_root_norm_strip hz) hL₀.le
    _ ≤ 2 / ((1/4)*(1+z.re^2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hL
    _ = _ := by
      field_simp; ring

theorem capillary_residual_symbol_norm {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖residualStripSymbol capillaryModel z‖ ≤ 8 / ((1+|z.re|)*Real.sqrt (1+|z.re|)) := by
  change ‖dispersionRoot 3 z / (1+(capillaryModel.lift : ℂ)*z^2)‖ ≤ _
  rw [norm_div]
  have hL := capillary_lift_lower_strip hz
  have hL₀ : 0 < ‖1+(capillaryModel.lift : ℂ)*z^2‖ :=
    (by positivity : 0 < (3/4 : ℝ)*(1+z.re^2)).trans_le hL
  have hp : 0 < 1+|z.re| := by positivity
  have hs := Real.sqrt_pos.2 hp
  have hq : (1+|z.re|)^2/2 ≤ 1+z.re^2 := by
    have hh := sq_abs z.re
    nlinarith [sq_nonneg (|z.re|-1)]
  calc
    _ ≤ (3*Real.sqrt (1+|z.re|)) / ‖1+(capillaryModel.lift : ℂ)*z^2‖ :=
      div_le_div_of_nonneg_right (capillary_root_norm_strip hz) hL₀.le
    _ ≤ (3*Real.sqrt (1+|z.re|)) / ((3/4)*(1+z.re^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL
    _ ≤ (3*Real.sqrt (1+|z.re|)) / ((3/4)*((1+|z.re|)^2/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt hp.le]

theorem gravity_zeroth_symbol_norm {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖zerothStripSymbol gravityModel z‖ ≤ (400/3) / (1+z.re^2) := by
  change ‖((dispersionRoot 0 z - ((11/10 : ℝ) : ℂ))*(1+(gravityModel.lift : ℂ)*z^2))⁻¹‖ ≤ _
  rw [norm_inv, norm_mul]
  push_cast
  rw [← one_div]
  change 1 / (‖dispersionRoot 0 z-(11/10 : ℂ)‖*‖1+(gravityModel.lift : ℂ)*z^2‖) ≤ _
  calc
    _ ≤ 1/((3/100)*((1/4)*(1+z.re^2))) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (gravity_complex_gap hz) (gravity_lift_lower_strip hz) (by positivity) (norm_nonneg _))
    _ = _ := by
      field_simp; ring

theorem capillary_zeroth_symbol_norm {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖zerothStripSymbol capillaryModel z‖ ≤ (80/3) / (1+z.re^2) := by
  change ‖((dispersionRoot 3 z - ((4/5 : ℝ) : ℂ))*(1+(capillaryModel.lift : ℂ)*z^2))⁻¹‖ ≤ _
  rw [norm_inv, norm_mul]
  push_cast
  rw [← one_div]
  change 1 / (‖dispersionRoot 3 z-(4/5 : ℂ)‖*‖1+(capillaryModel.lift : ℂ)*z^2‖) ≤ _
  calc
    _ ≤ 1/((1/20)*((3/4)*(1+z.re^2))) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (capillary_complex_gap hz) (capillary_lift_lower_strip hz) (by positivity) (norm_nonneg _))
    _ = _ := by
      field_simp; ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
