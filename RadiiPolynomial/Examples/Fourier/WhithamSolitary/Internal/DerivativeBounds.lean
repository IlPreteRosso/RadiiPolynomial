import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Horizontal
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ZerothKernelFacts

/-! Strip bounds for derivative symbols before Gaussian regularization. -/

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem norm_tanh_bound_half {z : ℂ} (hz : |z.im| ≤ 1/2) :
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

theorem norm_le_abs_coordinates (z : ℂ) : ‖z‖ ≤ |z.re|+|z.im| := by
  conv_lhs => rw [← Complex.re_add_im z]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

private theorem gravity_lift_for_strip {z : ℂ} (hz : |z.im| ≤ 1/2) :
    (1/4 : ℝ)*(1+z.re^2) ≤ ‖1+(gravityModel.lift : ℂ)*z^2‖ := by
  apply liftNorm_lower (gravity_lift_lower.trans' (by norm_num)) _ gravity_lift_lower hz
  change (1/4 : ℝ) ≤ 1-(4/Real.pi^2)*(1/2)^2
  have hπ : 0 < Real.pi^2 := by positivity
  field_simp
  nlinarith [Real.pi_gt_three]

private theorem capillary_lift_for_strip {z : ℂ} (hz : |z.im| ≤ 1/4) :
    (3/4 : ℝ)*(1+z.re^2) ≤ ‖1+(capillaryModel.lift : ℂ)*z^2‖ :=
  liftNorm_lower (by norm_num [capillaryModel]) (by norm_num [capillaryModel])
    (by norm_num [capillaryModel]) hz

private theorem gravity_root_tail {z : ℂ} (hz : |z.im| ≤ 1/2) (hx : 8 ≤ |z.re|) :
    ‖dispersionRoot 0 z‖ ≤ 1 / Real.sqrt |z.re| := by
  have hX : 0 < |z.re| := (by norm_num : (0:ℝ) < 8).trans_le hx
  have hY : 0 < ‖z‖ := hX.trans_le (Complex.abs_re_le_norm z)
  have hZ : z ≠ 0 := norm_pos_iff.1 hY
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← norm_pow, dispersionRoot_square, dispersionSq, ite_eq_right hZ, div_pow,
    Real.sq_sqrt hX.le]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,one_div,one_pow,norm_mul,norm_inv]
  simpa only [div_eq_mul_inv,one_mul] using
    (div_le_div_of_nonneg_right (norm_tanh_bound_half hz) (norm_nonneg _)).trans
      (one_div_le_one_div_of_le hX (Complex.abs_re_le_norm z))

private theorem gravity_tail_gap {z : ℂ} (hz : |z.im| ≤ 1/2) (hx : 8 ≤ |z.re|) :
    (1/2 : ℝ) ≤ ‖dispersionRoot 0 z - (11/10 : ℂ)‖ := by
  have hX : (2:ℝ) ≤ Real.sqrt |z.re| := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (abs_nonneg _)]
    linarith
  have hB : ‖dispersionRoot 0 z‖ ≤ 1/2 :=
    (gravity_root_tail hz hx).trans (one_div_le_one_div_of_le (by norm_num) hX)
  have h := norm_sub_norm_le (11/10 : ℂ) (dispersionRoot 0 z)
  rw [norm_sub_rev,show ‖(11/10:ℂ)‖ = (11/10 : ℝ) by norm_num [norm_div]] at h
  linarith

theorem gravity_first_tail {z : ℂ} (hz : |z.im| ≤ 1/2) (hx : 8 ≤ |z.re|) :
    ‖firstStripSymbol gravityModel z‖ ≤ 8/Real.sqrt |z.re| := by
  let x := |z.re|
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 8).trans_le hx
  have hZ : ‖z‖ ≤ 2*x := by linarith [norm_le_abs_coordinates z,hz]
  have hSmall : (1/4:ℝ)*x^2 ≤ (1/4)*(1+z.re^2) := by
    unfold x
    rw [sq_abs]
    linarith
  have hL := hSmall.trans (gravity_lift_for_strip hz)
  change ‖(Complex.I*z)*(((dispersionRoot 0 z-((11/10:ℝ):ℂ))*(1+(gravityModel.lift:ℂ)*z^2))⁻¹)‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_inv,norm_mul]
  push_cast
  rw [← div_eq_mul_inv]
  calc
    _ ≤ (2*x)/(‖dispersionRoot 0 z-(11/10:ℂ)‖*‖1+(gravityModel.lift:ℂ)*z^2‖) :=
      div_le_div_of_nonneg_right hZ (by positivity)
    _ ≤ 2*x/((1/2)*((1/4)*x^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (gravity_tail_gap hz hx) hL (by positivity) (norm_nonneg _))
    _ = 16/x := by field_simp; ring
    _ ≤ _ := by
      have hs : 2 ≤ Real.sqrt x := by
        apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
        rw [Real.sq_sqrt hx₀.le]; linarith
      apply (div_le_div_iff₀ hx₀ (Real.sqrt_pos.2 hx₀)).2
      have hs2 := Real.sq_sqrt hx₀.le
      nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)]

theorem gravity_second_tail {z : ℂ} (hz : |z.im| ≤ 1/2) (hx : 8 ≤ |z.re|) :
    ‖secondStripSymbol gravityModel z‖ ≤ 8/Real.sqrt |z.re| := by
  have hsub : (dispersionRoot 0 z-(11/10:ℂ)) ≠ 0 := by
    have h := gravity_tail_gap hz hx
    intro h0
    rw [h0,norm_zero] at h
    norm_num at h
  have hForm : secondStripSymbol gravityModel z =
      dispersionRoot 0 z / ((11/10:ℂ)*(dispersionRoot 0 z-(11/10:ℂ))) := by
    unfold secondStripSymbol
    rw [show gravityModel.surfaceTension=0 from rfl,ite_eq_left rfl]
    change (dispersionRoot 0 z-((11/10:ℝ):ℂ))⁻¹ + (((11/10:ℝ):ℂ))⁻¹ = _
    push_cast
    let c : ℂ := 11/10
    let w := dispersionRoot 0 z
    have hc : c ≠ 0 := by norm_num [c]
    have hl : w-c ≠ 0 := hsub
    change (w-c)⁻¹+c⁻¹ = w/(c*(w-c))
    apply (eq_div_iff (mul_ne_zero hc hl)).2
    rw [add_mul]
    have h₁ : (w-c)⁻¹*(c*(w-c)) = c := by
      rw [mul_left_comm,inv_mul_cancel₀ hl,mul_one]
    have h₂ : c⁻¹*(c*(w-c)) = w-c := by
      rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    rw [h₁,h₂]
    ring
  rw [hForm,norm_div,norm_mul,show ‖(11/10:ℂ)‖=(11/10:ℝ) by norm_num [norm_div]]
  have hx₀ : 0 < |z.re| := (by norm_num : (0:ℝ) < 8).trans_le hx
  calc
    _ ≤ (1/Real.sqrt |z.re|) / ((11/10)*‖dispersionRoot 0 z-(11/10:ℂ)‖) :=
      div_le_div_of_nonneg_right (gravity_root_tail hz hx) (by positivity)
    _ ≤ (1/Real.sqrt |z.re|)/((11/10)*(1/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left (gravity_tail_gap hz hx) (by norm_num))
    _ ≤ _ := by
      have hp := Real.sqrt_pos.2 hx₀
      field_simp
      norm_num

private theorem capillary_gap_for_tail {z : ℂ} (hz : |z.im| ≤ 1/4) (hx : 8 ≤ |z.re|) :
    (1/6 : ℝ)*Real.sqrt |z.re| ≤ ‖dispersionRoot 3 z-(4/5:ℂ)‖ := by
  have h2 := capillary_complex_tail_gap hz (by linarith)
  have hS : (5/3 : ℝ)*Real.sqrt |z.re| ≤ Real.sqrt (3*|z.re|) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (by positivity)]
    nlinarith [abs_nonneg z.re]
  exact (by linarith [mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ) ≤ 1/10)] :
    (1/6 : ℝ)*Real.sqrt |z.re| ≤ (1/10)*Real.sqrt (3*|z.re|)).trans h2

theorem capillary_second_tail {z : ℂ} (hz : |z.im| ≤ 1/4) (hx : 8 ≤ |z.re|) :
    ‖secondStripSymbol capillaryModel z‖ ≤ 8/Real.sqrt |z.re| := by
  unfold secondStripSymbol
  rw [ite_eq_right (show capillaryModel.surfaceTension ≠ 0 by norm_num [capillaryModel])]
  change ‖(dispersionRoot 3 z-((4/5:ℝ):ℂ))⁻¹ + (0:ℂ)‖ ≤ _
  push_cast
  rw [add_zero,norm_inv,← one_div]
  have hp : 0 < Real.sqrt |z.re| := Real.sqrt_pos.2 (by linarith)
  calc
    _ ≤ 1/((1/6)*Real.sqrt |z.re|) :=
      one_div_le_one_div_of_le (by positivity) (capillary_gap_for_tail hz hx)
    _ ≤ _ := by field_simp; norm_num

theorem capillary_first_tail {z : ℂ} (hz : |z.im| ≤ 1/4) (hx : 8 ≤ |z.re|) :
    ‖firstStripSymbol capillaryModel z‖ ≤ 8/Real.sqrt |z.re| := by
  let x := |z.re|
  have hx₀ : 0 < x := (by norm_num : (0:ℝ) < 8).trans_le hx
  have hZ : ‖z‖ ≤ 2*x := by linarith [norm_le_abs_coordinates z,hz]
  have hSmall : (3/4:ℝ)*x^2 ≤ (3/4)*(1+z.re^2) := by
    unfold x
    rw [sq_abs]
    linarith
  have hL := hSmall.trans (capillary_lift_for_strip hz)
  change ‖(Complex.I*z)*(((dispersionRoot 3 z-((4/5:ℝ):ℂ))*(1+(capillaryModel.lift:ℂ)*z^2))⁻¹)‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_inv,norm_mul]
  push_cast
  rw [← div_eq_mul_inv]
  calc
    _ ≤ (2*x)/(‖dispersionRoot 3 z-(4/5:ℂ)‖*‖1+(capillaryModel.lift:ℂ)*z^2‖) :=
      div_le_div_of_nonneg_right hZ (by positivity)
    _ ≤ 2*x/(((1/6)*Real.sqrt x)*((3/4)*x^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (capillary_gap_for_tail hz hx) hL (by positivity) (norm_nonneg _))
    _ ≤ _ := by
      have hp := Real.sqrt_pos.2 hx₀
      apply (div_le_div_iff₀ (by positivity) hp).2
      nlinarith [mul_le_mul_of_nonneg_left (show 16*x ≤ 8*x^2 by
          nlinarith [mul_nonneg hx₀.le (show 0 ≤ x-8 by linarith)]) hp.le]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
