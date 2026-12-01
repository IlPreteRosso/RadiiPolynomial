import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolsInStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem norm_cosh_le_cosh_real (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.cosh |z.re| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).1
  rw [← Complex.normSq_eq_norm_sq, normSq_cosh_strip_formula, Real.cosh_abs]
  linarith [sq_nonneg (Real.sin z.im)]

private theorem sinh_abs_square (x : ℝ) : Real.sinh |x| ^ 2 = Real.sinh x ^ 2 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]

private theorem sin_abs_square (x : ℝ) : Real.sin |x| ^ 2 = Real.sin x ^ 2 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]

private theorem norm_sinh_ge_sinh_real (z : ℂ) :
    Real.sinh |z.re| ≤ ‖Complex.sinh z‖ := by
  apply (sq_le_sq₀ (Real.sinh_nonneg_iff.2 (abs_nonneg _)) (norm_nonneg _)).1
  rw [← Complex.normSq_eq_norm_sq, normSq_sinh_strip_formula, sinh_abs_square]
  linarith [sq_nonneg (Real.sin z.im)]

private theorem norm_cosh_pos_of_quarter {z : ℂ} (hz : |z.im| ≤ 1/4) :
    0 < ‖Complex.cosh z‖ :=
  norm_pos_iff.2 (cosh_ne_zero_of_strip (hz.trans_lt (by linarith [Real.pi_gt_three])))

private theorem norm_tanh_ge_tanh_real {z : ℂ} (hz : |z.im| ≤ 1/4) :
    Real.tanh |z.re| ≤ ‖Complex.tanh z‖ := by
  rw [Real.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, norm_div]
  exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.2 (abs_nonneg _))
    (norm_cosh_pos_of_quarter hz) (norm_cosh_le_cosh_real z) |>.trans
    (div_le_div_of_nonneg_right (norm_sinh_ge_sinh_real z) (norm_nonneg _))

private theorem sin_quarter_bound {y : ℝ} (hy : |y| ≤ 1/4) :
    (95/96 : ℝ) * |y| ≤ Real.sin |y| := by
  have habs := abs_nonneg y
  have hsq : |y|^2 ≤ (1/4 : ℝ)^2 := (pow_le_pow_left₀ habs hy 2)
  have hc := mul_le_mul_of_nonneg_right hsq habs
  nlinarith only [Real.sin_ge_sub_cube habs, hc]

private theorem norm_sinh_ge_scaled {z : ℂ} (hz : |z.im| ≤ 1/4) :
    (95/96 : ℝ) * ‖z‖ ≤ ‖Complex.sinh z‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_sinh_strip_formula,
    Complex.normSq_apply]
  have h₀ := pow_le_pow_left₀ (abs_nonneg z.re) ((Real.self_le_sinh_iff).2 (abs_nonneg z.re)) 2
  rw [sq_abs, sinh_abs_square] at h₀
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (95/96 : ℝ)*|z.im|) (sin_quarter_bound hz) 2
  rw [mul_pow, sq_abs, sin_abs_square] at h₁
  nlinarith only [h₀, h₁, sq_nonneg z.re]

private theorem norm_polynomial_lower {z : ℂ} (hz : |z.im| ≤ 1/4) :
    (13/16 : ℝ) + 3*|z.re|^2 ≤ ‖1+(3 : ℂ)*z^2‖ := by
  have hi := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  rw [sq_abs] at hi ⊢
  apply le_trans _ (Complex.re_le_norm _)
  have hr : (3 : ℂ).re = 3 := by norm_num
  have hm : (3 : ℂ).im = 0 := by norm_num
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, hr, hm, pow_two, zero_mul, sub_zero]
  nlinarith

private theorem cosh_small_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2/5) :
    Real.cosh x ≤ 25/23 := by
  have h := Real.cosh_le_exp_half_sq x
  have h₀ : x^2/2 ≤ (2/25 : ℝ) := by
    nlinarith [pow_le_pow_left₀ hx hx' 2]
  refine h.trans ((Real.exp_le_exp.2 h₀).trans ?_)
  have he := Real.exp_le_two_add_div_two_sub (x := (2/25 : ℝ)) (by norm_num) (by norm_num)
  have hb : (2+(2/25 : ℝ))/(2-(2/25 : ℝ)) ≤ 25/23 := by norm_num
  exact he.trans hb

private theorem norm_dispersionSq_small {z : ℂ} (hz : |z.im| ≤ 1/4)
    (hRe : |z.re| ≤ 2/5) (h0 : z ≠ 0) :
    (289/400 : ℝ) ≤ ‖dispersionSq 3 z‖ := by
  have hZ : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hC : ‖Complex.cosh z‖ ≤ 25/23 := (norm_cosh_le_cosh_real z).trans (cosh_small_bound (abs_nonneg _) hRe)
  have hP : (13/16 : ℝ) ≤ ‖1+(3 : ℂ)*z^2‖ := by
    linarith [norm_polynomial_lower hz, sq_nonneg |z.re|]
  rw [dispersionSq, ite_eq_right h0, tanh_eq_sinh_div_cosh, norm_mul, norm_div, norm_div]
  have h1 : (95/96 : ℝ)*‖z‖/(25/23) ≤ ‖Complex.sinh z‖ / ‖Complex.cosh z‖ :=
    (div_le_div_of_nonneg_left (by positivity) (norm_cosh_pos_of_quarter hz) hC).trans
      (div_le_div_of_nonneg_right (norm_sinh_ge_scaled hz) (norm_nonneg _))
  have h2 : (13/16 : ℝ)/‖z‖ ≤ ‖1+(3 : ℂ)*z^2‖/‖z‖ :=
    div_le_div_of_nonneg_right hP hZ.le
  have hr := mul_le_mul h1 h2 (by positivity) (by positivity)
  apply le_trans _ hr
  field_simp
  norm_num

private theorem norm_z_large_re {z : ℂ} (hz : |z.im| ≤ 1/4) (hRe : 2/5 ≤ |z.re|) :
    ‖z‖ ≤ (6/5 : ℝ)*|z.re| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, sq_abs]
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/5) hRe 2
  have hb := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  rw [sq_abs] at ha hb
  nlinarith

private theorem norm_dispersionSq_large {z : ℂ} (hz : |z.im| ≤ 1/4)
    (hRe : 2/5 ≤ |z.re|) (h0 : z ≠ 0) :
    (5/6 : ℝ) ≤ ‖dispersionSq 3 z‖ := by
  let x := |z.re|
  have hx : 0 < x := (by norm_num : (0 : ℝ) < 2/5).trans_le hRe
  have hA := (tanh_enclosure hx.le).1.trans (norm_tanh_ge_tanh_real hz)
  have hB := norm_polynomial_lower hz
  have hX : x ≤ x/(1+x^2)*(13/16+3*x^2) := by
    have hp : (1+x^2 : ℝ) ≤ 13/16+3*x^2 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/5) hRe 2]
    calc
      _ = (x/(1+x^2))*(1+x^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hP : x ≤ ‖Complex.tanh z‖*‖1+(3 : ℂ)*z^2‖ := hX.trans (mul_le_mul hA hB (by positivity) (norm_nonneg _))
  have hn := norm_pos_iff.2 h0
  rw [dispersionSq, ite_eq_right h0, norm_mul, norm_div, ← mul_div_assoc]
  apply (le_div_iff₀ hn).2
  have ho := mul_le_mul_of_nonneg_left (norm_z_large_re hz hRe) (by norm_num : (0 : ℝ) ≤ 5/6)
  change (5/6 : ℝ)*‖z‖ ≤ ‖Complex.tanh z‖ * ‖1+(3 : ℂ)*z^2‖
  exact (ho.trans_eq (by change (5/6 : ℝ)*((6/5)*x) = x; ring)).trans hP

/-- Full-strip speed gap for \(T=3,c=4/5\) without numerical subdivision. -/
theorem capillary_complex_gap {z : ℂ} (hz : |z.im| ≤ 1/4) :
    (1/20 : ℝ) ≤ ‖dispersionRoot 3 z - (4/5 : ℂ)‖ := by
  have hNorm : (289/400 : ℝ) ≤ ‖dispersionSq 3 z‖ := by
    by_cases e : z = 0
    · subst z
      norm_num [dispersionSq]
    rcases le_total |z.re| (2/5) with h|h
    · exact norm_dispersionSq_small hz h e
    · exact (by norm_num : (289/400 : ℝ) ≤ 5/6).trans (norm_dispersionSq_large hz h e)
  have hR : (17/20 : ℝ) ≤ ‖dispersionRoot 3 z‖ := by
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1
    rw [← norm_pow, dispersionRoot_square]
    exact (by norm_num : ((17/20 : ℝ)^2) ≤ 289/400).trans hNorm
  have h := norm_sub_norm_le (dispersionRoot 3 z) (4/5 : ℂ)
  have h45 : ‖(4/5 : ℂ)‖ = (4/5 : ℝ) := by norm_num [norm_div]
  rw [h45] at h
  linarith

private theorem tanh_one_half_of_one_le {x : ℝ} (h : 1 ≤ x) : (1/2 : ℝ) ≤ Real.tanh x := by
  rw [Real.tanh_eq, Real.exp_neg]
  apply (le_div_iff₀ (by positivity)).2
  have he : 3 ≤ Real.exp x * Real.exp x := by
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (x+x)]
  have hm : 3 * (Real.exp x)⁻¹ ≤ Real.exp x := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 he
  linarith

/-- On the exterior edge the capillary speed gap grows as the square root
of the angular frequency, also without interval subdivision. -/
theorem capillary_complex_tail_gap {z : ℂ} (hz : |z.im| ≤ 1/4)
    (hRe : 1 ≤ |z.re|) :
    (1/10 : ℝ) * Real.sqrt (3*|z.re|) ≤ ‖dispersionRoot 3 z - (4/5 : ℂ)‖ := by
  let x := |z.re|
  have hx : 0 < x := (by norm_num : (0 : ℝ) < 1).trans_le hRe
  have h0 : z ≠ 0 := by
    intro e
    rw [e, Complex.zero_re, abs_zero] at hRe
    norm_num at hRe
  have hZ : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hA := (tanh_one_half_of_one_le hRe).trans (norm_tanh_ge_tanh_real hz)
  have hB : 3*x^2 ≤ ‖1+(3 : ℂ)*z^2‖ := by
    linarith [norm_polynomial_lower hz]
  have hP : (1/2 : ℝ)*(3*x^2) ≤ ‖Complex.tanh z‖ * ‖1+(3 : ℂ)*z^2‖ :=
    mul_le_mul hA hB (by positivity) (norm_nonneg _)
  have hX : (5/12 : ℝ)*(3*x) ≤ ‖dispersionSq 3 z‖ := by
    rw [dispersionSq, ite_eq_right h0, norm_mul, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hZ).2
    have hx' : (2/5 : ℝ) ≤ |z.re| := (by norm_num : (2/5 : ℝ) ≤ 1).trans hRe
    calc
      _ ≤ (5/12 : ℝ)*(3*x)*((6/5)*x) :=
        mul_le_mul_of_nonneg_left (norm_z_large_re hz hx') (by positivity)
      _ = (1/2 : ℝ)*(3*x^2) := by ring
      _ ≤ _ := hP
  have hR : (3/5 : ℝ)*Real.sqrt (3*x) ≤ ‖dispersionRoot 3 z‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [mul_pow, Real.sq_sqrt (by positivity), ← norm_pow, dispersionRoot_square]
    exact (by nlinarith [show 0 ≤ x from hx.le] :
      (3/5 : ℝ)^2*(3*x) ≤ (5/12)*(3*x)).trans hX
  have hm : (8/5 : ℝ) ≤ Real.sqrt (3*x) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have h := norm_sub_norm_le (dispersionRoot 3 z) (4/5 : ℂ)
  have h45 : ‖(4/5 : ℂ)‖ = (4/5 : ℝ) := by norm_num [norm_div]
  rw [h45] at h
  linarith

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
