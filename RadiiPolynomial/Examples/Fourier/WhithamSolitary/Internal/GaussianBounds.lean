import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeRanges
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

/-- Fixed regularization of the decaying derivative symbols. -/
def smoothSymbol (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((-(1/10^22 : ℝ) : ℂ)*z^2)*g z

theorem analytic_smoothSymbol {g : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (smoothSymbol g) z :=
  (by unfold smoothSymbol; exact (by fun_prop :
    AnalyticAt ℂ (fun w : ℂ => Complex.exp ((-(1/10^22 : ℝ) : ℂ)*w^2)) z).mul h)

theorem real_symbol_smoothing_error (g : ℂ → ℂ)
    (hb : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ 1200)
    (ht : ∀ x : ℝ, 8 ≤ |x| → ‖g (x : ℂ)‖ ≤ 8/Real.sqrt |x|) (x : ℝ) :
    ‖g (x : ℂ)-smoothSymbol g x‖ ≤ 1/800 := by
  let τ := (1/10^22 : ℝ)*x^2
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hE : Complex.exp ((-(1/10^22 : ℝ) : ℂ)*(x:ℂ)^2) = (Real.exp (-τ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    unfold τ
    push_cast
    ring
  have h0 : ‖g (x : ℂ)-smoothSymbol g x‖ = (1-Real.exp (-τ))*‖g (x : ℂ)‖ := by
    rw [smoothSymbol,hE,← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ)))]
  rw [h0]
  by_cases hx : |x| ≤ 10^8
  · have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hx2
    have he : 1-Real.exp (-τ) ≤ τ := by linarith [Real.add_one_le_exp (-τ)]
    have hτ' : τ ≤ 1/10^6 := by unfold τ; nlinarith
    exact (mul_le_mul (he.trans hτ') (hb x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · have hx' : (10^8 : ℝ) ≤ |x| := (lt_of_not_ge hx).le
    have hs : (10000 : ℝ) ≤ Real.sqrt |x| := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt (abs_nonneg _)]
      exact (by norm_num : (10000 : ℝ)^2 ≤ 10^8).trans hx'
    have hBound : ‖g (x : ℂ)‖ ≤ 8/10000 :=
      (ht x (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
    have he : 1-Real.exp (-τ) ≤ 1 := by linarith [Real.exp_nonneg (-τ)]
    exact (mul_le_mul he hBound (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem smooth_strip_amplitude {z : ℂ} (hz : |z.im| ≤ 1/2) :
    ‖Complex.exp ((-(1/10^22 : ℝ) : ℂ)*z^2)‖ ≤
      (11/10)*Real.exp (-(1/10^22 : ℝ)*z.re^2) := by
  rw [Complex.norm_exp]
  have h : (((-(1/10^22 : ℝ) : ℂ)*z^2) : ℂ).re =
      -(1/10^22 : ℝ)*z.re^2+(1/10^22 : ℝ)*z.im^2 := by
    simp only [pow_two,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    ring
  rw [h,Real.exp_add]
  have hi := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  rw [sq_abs] at hi
  have hm : (1/10^22 : ℝ)*z.im^2 ≤ 1/100 := by nlinarith
  have he : Real.exp (1/100 : ℝ) ≤ 11/10 := by
    exact (Real.exp_le_two_add_div_two_sub (by norm_num : 0 ≤ (1/100 : ℝ))
      (by norm_num)).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hm).trans he) (Real.exp_nonneg _)).trans_eq
    (mul_comm _ _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
