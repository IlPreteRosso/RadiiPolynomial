import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeBounds

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem gravity_first_small {z : ℂ} (hz : |z.im| ≤ 1/2) (hx : |z.re| ≤ 8) :
    ‖firstStripSymbol gravityModel z‖ ≤ 1200 := by
  change ‖(Complex.I*z)*zerothStripSymbol gravityModel z‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  have hZ : ‖z‖ ≤ 17/2 := by linarith [norm_le_abs_coordinates z]
  have hg : ‖zerothStripSymbol gravityModel z‖ ≤ 400/3 :=
    (gravity_zeroth_symbol_norm hz).trans (div_le_self (by norm_num) (by linarith [sq_nonneg z.re]))
  exact (mul_le_mul hZ hg (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem capillary_first_small {z : ℂ} (hz : |z.im| ≤ 1/4) (hx : |z.re| ≤ 8) :
    ‖firstStripSymbol capillaryModel z‖ ≤ 1200 := by
  change ‖(Complex.I*z)*zerothStripSymbol capillaryModel z‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  have hZ : ‖z‖ ≤ 17/2 := by linarith [norm_le_abs_coordinates z]
  have hg : ‖zerothStripSymbol capillaryModel z‖ ≤ 80/3 :=
    (capillary_zeroth_symbol_norm hz).trans (div_le_self (by norm_num) (by linarith [sq_nonneg z.re]))
  exact (mul_le_mul hZ hg (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem gravity_second_small {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖secondStripSymbol gravityModel z‖ ≤ 1200 := by
  unfold secondStripSymbol
  rw [show gravityModel.surfaceTension=0 from rfl,ite_eq_left rfl]
  change ‖(dispersionRoot 0 z-((11/10:ℝ):ℂ))⁻¹+(((11/10:ℝ):ℂ))⁻¹‖ ≤ _
  push_cast
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv,norm_inv,show ‖(11/10:ℂ)‖=(11/10:ℝ) by norm_num [norm_div],← one_div]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/100) (gravity_complex_gap hz)
  linarith

private theorem capillary_second_small {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖secondStripSymbol capillaryModel z‖ ≤ 1200 := by
  unfold secondStripSymbol
  rw [ite_eq_right (show capillaryModel.surfaceTension ≠ 0 by norm_num [capillaryModel])]
  change ‖(dispersionRoot 3 z-((4/5:ℝ):ℂ))⁻¹+(0:ℂ)‖ ≤ _
  push_cast
  rw [add_zero,norm_inv,← one_div]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/20) (capillary_complex_gap hz)
  linarith

private theorem from_tail_bound {x q : ℝ} (hx : 8 ≤ |x|) (hq : q ≤ 8/Real.sqrt |x|) :
    q ≤ 1200 := by
  have hp : 1 ≤ Real.sqrt |x| := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (abs_nonneg _)]
    linarith
  exact hq.trans ((div_le_self (by norm_num) hp).trans (by norm_num))

theorem gravity_first_uniform {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖firstStripSymbol gravityModel z‖ ≤ 1200 := by
  rcases le_total |z.re| 8 with h|h
  · exact gravity_first_small hz h
  · exact from_tail_bound h (gravity_first_tail hz h)

theorem capillary_first_uniform {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖firstStripSymbol capillaryModel z‖ ≤ 1200 := by
  rcases le_total |z.re| 8 with h|h
  · exact capillary_first_small hz h
  · exact from_tail_bound h (capillary_first_tail hz h)

theorem gravity_second_uniform {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖secondStripSymbol gravityModel z‖ ≤ 1200 :=
  gravity_second_small hz

theorem capillary_second_uniform {z : ℂ} (hz : |z.im| ≤ 1/4) :
    ‖secondStripSymbol capillaryModel z‖ ≤ 1200 :=
  capillary_second_small hz

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
