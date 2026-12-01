import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolsInStrip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
open MeasureTheory Complex Set
open scoped Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem tanh_hasDerivAt {w : ℂ} (h : Complex.cosh w ≠ 0) :
    HasDerivAt Complex.tanh ((Complex.cosh w)^2)⁻¹ w := by
  have hd := (Complex.hasDerivAt_sinh w).div (Complex.hasDerivAt_cosh w) h
  have hf : Complex.sinh / Complex.cosh = Complex.tanh :=
    funext fun x => (Complex.tanh_eq_sinh_div_cosh (x := x)).symm
  rw [hf, ← pow_two, ← pow_two, Complex.cosh_sq_sub_sinh_sq] at hd
  simpa only [one_div] using hd

theorem gravity_dispersionSq_bound {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖dispersionSq 0 z‖ ≤ 10/9 := by
  by_cases h0 : z = 0
  · subst z
    norm_num [dispersionSq]
  let G := fun t : ℝ => Complex.tanh ((t : ℂ)*z) / z
  let H := fun t : ℝ => ((Complex.cosh ((t : ℂ)*z))^2)⁻¹
  have hIm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |((t : ℂ)*z).im| ≤ t/2 := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, abs_mul,
      abs_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_left hz ht.1]
  have hN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Complex.cosh ((t : ℂ)*z) ≠ 0 :=
    cosh_ne_zero_of_strip ((hIm t ht).trans_lt (by linarith [ht.2,Real.pi_gt_three]))
  have hD (t : ℝ) (ht : t ∈ [[(0 : ℝ),1]]) : HasDerivAt G (H t) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rwa [uIcc_of_le (by norm_num)] at ht
    have hd₁ : HasDerivAt (fun u : ℝ => (u : ℂ)*z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hd₂ := ((tanh_hasDerivAt (hN t ht')).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hd₁
    have h := hd₂.div_const z
    convert h using 1
    · rfl
    · change ((Complex.cosh ((t : ℂ)*z))^2)⁻¹ = z * ((Complex.cosh ((t : ℂ)*z))^2)⁻¹ / z
      simp [mul_div_cancel_left₀ _ h0]
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := by
    unfold H
    exact (show Continuous (fun t : ℝ => Complex.cosh ((t : ℂ)*z)^2) by fun_prop).continuousOn.inv₀
      (fun t ht => pow_ne_zero 2 (hN t ht))
  have hi : IntervalIntegrable H volume 0 1 :=
    (by rwa [uIcc_of_le (by norm_num)] : ContinuousOn H [[(0 : ℝ),1]]).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi
  have he' : (∫ t in (0 : ℝ)..1, H t) = dispersionSq 0 z := by
    simpa [G, dispersionSq, h0, div_eq_mul_inv] using he
  rw [← he']
  refine (intervalIntegral.norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
    (f := H) (by norm_num)).trans ?_
  let P := fun t : ℝ => 1+t^2/3
  have hP : IntervalIntegrable P volume 0 1 :=
    (show Continuous P by unfold P; fun_prop).intervalIntegrable _ _
  have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖H t‖ ≤ P t := by
    have htq : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
    have hC : 1-t^2/4 ≤ Complex.normSq (Complex.cosh ((t : ℂ)*z)) := by
      rw [normSq_cosh_strip_formula, Real.cosh_sq]
      have h := (Real.abs_sin_le_abs (x := ((t : ℂ)*z).im)).trans (hIm t ht)
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hSq
      nlinarith [sq_nonneg (Real.sinh 0),sq_nonneg (Real.sinh 1),
        sq_nonneg (Real.sinh ((t : ℂ)*z).re)]
    have heH : ‖H t‖ = (Complex.normSq (Complex.cosh ((t : ℂ)*z)))⁻¹ := by
      unfold H
      rw [norm_inv, norm_pow, Complex.normSq_eq_norm_sq]
    rw [heH, ← one_div]
    have hp : 0 < 1-t^2/4 := by linarith
    apply (one_div_le_one_div_of_le hp hC).trans
    change 1 / (1-t^2/4) ≤ 1+t^2/3
    apply (div_le_iff₀ hp).2
    have hd := mul_nonneg (sq_nonneg t) (sub_nonneg.2 htq)
    nlinarith
  have hBound := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) (by norm_num)
    hi.norm hP hM
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, P t := hBound
    _ = _ := by
      unfold P
      rw [intervalIntegral.integral_add (by simp) (by
        exact (show Continuous (fun t : ℝ => t^2/3) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_div, integral_pow]
      norm_num

theorem gravity_complex_gap {z : ℂ} (hz : |z.im| ≤ 1/2) :
    (3/100 : ℝ) ≤ ‖dispersionRoot 0 z - (11/10 : ℂ)‖ := by
  have hn : ‖dispersionRoot 0 z‖ ^ 2 ≤ 10/9 := by
    rw [← norm_pow, dispersionRoot_square]
    exact gravity_dispersionSq_bound hz
  have hp : ‖dispersionRoot 0 z‖ ≤ 107/100 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
    exact hn.trans (by norm_num)
  have h := norm_sub_norm_le (11/10 : ℂ) (dispersionRoot 0 z)
  rw [norm_sub_rev] at h
  have h11 : ‖(11/10 : ℂ)‖ = (11/10 : ℝ) := by norm_num [norm_div]
  rw [h11] at h
  linarith

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
