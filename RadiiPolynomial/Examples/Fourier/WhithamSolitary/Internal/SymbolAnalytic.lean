import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolBranch
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
import Mathlib.Analysis.Analytic.Order

noncomputable section
open Complex Filter Set
open scoped Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private def sinhQuotient (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sinh z / z

private theorem sinhQuotient_analytic_zero : AnalyticAt ℂ sinhQuotient 0 := by
  obtain ⟨g, hg, heq⟩ :=
    (Complex.analyticAt_sinh (x := 0)).exists_eventuallyEq_sum_add_pow_mul 1
  have he : Complex.sinh =ᶠ[𝓝 (0 : ℂ)] (fun z => z*g z) := by
    filter_upwards [heq] with z hz
    simpa [Finset.sum_range_one, smul_eq_mul] using hz
  have hdg : HasDerivAt (fun z => z*g z) (g 0) 0 := by
    simpa [Pi.mul_def] using ((hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt)
  have h₁ : HasDerivAt Complex.sinh (g 0) 0 := hdg.congr_of_eventuallyEq he
  have h₂ : HasDerivAt Complex.sinh 1 0 := by simpa using Complex.hasDerivAt_sinh 0
  have hEq : g 0 = 1 := h₁.unique h₂
  apply hg.congr
  filter_upwards [he] with z hz
  by_cases h : z = 0
  · simp [sinhQuotient, h, hEq]
  · rw [sinhQuotient, ite_eq_right h, hz]
    exact (mul_div_cancel_left₀ _ h).symm

theorem dispersionSq_analytic {T : ℝ} {z : ℂ} (hz : |z.im| < Real.pi/2) :
    AnalyticAt ℂ (dispersionSq T) z := by
  by_cases h : z = 0
  · subst z
    have hQ : AnalyticAt ℂ (fun w => (1+(T : ℂ)*w^2)*sinhQuotient w / Complex.cosh w) 0 := by
      apply AnalyticAt.div ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1+(T : ℂ)*w^2) 0).mul
        sinhQuotient_analytic_zero) Complex.analyticAt_cosh
      simp
    apply hQ.congr
    apply Filter.Eventually.of_forall
    intro w
    by_cases e : w = 0
    · simp [dispersionSq, sinhQuotient, e]
    · simp only [dispersionSq, sinhQuotient, ite_eq_right e, Complex.tanh_eq_sinh_div_cosh]
      ring
  · have hQ : AnalyticAt ℂ (fun w => (Complex.sinh w / Complex.cosh w) *
        ((1+(T : ℂ)*w^2)/w)) z := by
      apply AnalyticAt.mul (Complex.analyticAt_sinh.div Complex.analyticAt_cosh
        (cosh_ne_zero_of_strip hz))
      exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1+(T : ℂ)*w^2) z).div analyticAt_id h
    apply hQ.congr
    filter_upwards [eventually_ne_nhds h] with w hw
    simp [dispersionSq, hw, Complex.tanh_eq_sinh_div_cosh]

def dispersionRoot (T : ℝ) (z : ℂ) : ℂ := dispersionSq T z ^ (1/(2 : ℂ))

theorem dispersionRoot_analytic {T a : ℝ} (hT : 0 ≤ T) (ha : a < Real.pi/2)
    (hTa : 2*T*a^2 < 1) {z : ℂ} (hz : |z.im| ≤ a) :
    AnalyticAt ℂ (dispersionRoot T) z := by
  apply (dispersionSq_analytic (hz.trans_lt ha)).cpow analyticAt_const
  exact Complex.mem_slitPlane_iff.2 (Or.inl (dispersionSq_re_pos hT ha hTa hz))

theorem dispersionRoot_square (T : ℝ) (z : ℂ) : dispersionRoot T z ^ 2 = dispersionSq T z := by
  by_cases h : dispersionSq T z = 0
  · simp [dispersionRoot, h]
  · rw [dispersionRoot, pow_two, ← Complex.cpow_add _ _ h]
    norm_num

theorem dispersionRoot_ofReal {T : ℝ} (hT : 0 ≤ T) (q : ℝ) :
    dispersionRoot T q = (whithamSymbol T q : ℂ) := by
  by_cases h : q = 0
  · subst q
    simp [dispersionRoot, dispersionSq, whithamSymbol]
  have he : dispersionSq T q =
      ((Real.tanh q/q*(1+T*q^2) : ℝ) : ℂ) := by
    have hn : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    simp only [dispersionSq, ite_eq_right hn, ← Complex.ofReal_tanh]
    push_cast
    ring
  have hp : 0 ≤ Real.tanh q/q*(1+T*q^2) := by
    have hr := dispersionSq_re_pos hT (a := 0) (by positivity) (by norm_num)
      (z := (q : ℂ)) (by simp)
    rw [he, Complex.ofReal_re] at hr
    exact hr.le
  rw [dispersionRoot, he, whithamSymbol, ite_eq_right h, Real.sqrt_eq_rpow]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.ofReal_cpow (y := (1/2 : ℝ)) hp).symm

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
