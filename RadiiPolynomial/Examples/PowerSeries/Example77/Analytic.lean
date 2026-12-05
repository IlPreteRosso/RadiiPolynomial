import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Analytic
import RadiiPolynomial.Examples.PowerSeries.Example77.Certificate

/-! # Physical square-root equation for the certified coefficient state -/
open RadiiPolynomial MvPolyBridge
noncomputable section
namespace Example77.Cert

/-- The finite forcing evaluates as a polynomial at every real argument. -/
theorem eval_c_eq (lam0 : ℝ) (t : ℝ) :
    l1Weighted.eval (c lam0 : l1Weighted ν_val) t = lam0 + t := by
  rw [c, l1Weighted.eval_ofArray]
  simp [Finset.sum_range_succ, Array.getD_eq_getD_getElem?]

def xTilde : l1Weighted ν_val := test.root data_checks

theorem xTilde_F_zero : F lam0 xTilde = 0 := (residual_eq _).symm.trans (test.root_spec data_checks).2

/-- The family and the independently stated book equation select the same witness. -/
theorem xTilde_eq_main_choice : xTilde = main_theorem.exists.choose := by
  apply ExistsUnique.unique main_theorem ⟨(test.root_spec data_checks).1, xTilde_F_zero⟩
  exact main_theorem.exists.choose_spec

def x_analytic : ℝ → ℝ := fun t => l1Weighted.eval xTilde t

/-- The root defines a real-analytic function on the interior of its
evaluation interval. Its equation and error bound also hold at the endpoints. -/
theorem analyticOnNhd_x_analytic : AnalyticOnNhd ℝ x_analytic (Metric.ball 0 (ν_val : ℝ)) :=
  l1Weighted.analyticOnNhd_eval xTilde

theorem x_analytic_sq_eq {t : ℝ} (ht : |t| ≤ (ν_val : ℝ)) :
    (x_analytic t) ^ 2 = (lam0 : ℝ) + t := by
  have h := (test.observe data_checks ht).1
  change x_analytic t * x_analytic t = l1Weighted.eval (equation.forcing ν_val) t at h
  simpa only [pow_two, forcing_eq_c, eval_c_eq] using h

theorem x_analytic_error {t : ℝ} (ht : |t| ≤ (ν_val : ℝ)) :
    |x_analytic t - l1Weighted.eval sol t| ≤ (r₀ : ℝ) := (test.observe data_checks ht).2

/-- The finite centre is positive throughout the interval by more than the
certified error. This identifies which real square root evaluation selects. -/
theorem x_analytic_pos {t : ℝ} (ht : |t| ≤ (ν_val : ℝ)) : 0 < x_analytic t := by
  have hw : (ν_val : ℝ) = 1/4 := by
    change ((1/4 : ℚ) : ℝ) = 1/4
    norm_num
  have ht₄ : |t| ≤ (1/4 : ℝ) := hw ▸ ht
  have ht₂ : t^2 ≤ (1/4 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht₄ 2
  have hcenter : l1Weighted.eval sol t =
      5774/10000 + (8660/10000)*t - (6495/10000)*t^2 := by
    rw [sol, SeriesNewton.center, l1Weighted.eval_ofRatArray]
    norm_num [proposal, ā₀, ā₁, ā₂, Finset.sum_range_succ, Array.getD_eq_getD_getElem?]
    ring
  have herror := (abs_le.mp (x_analytic_error ht)).1
  rw [hcenter] at herror
  norm_num [r₀] at herror
  linarith [(abs_le.mp ht₄).1]

theorem x_analytic_sqrt {t : ℝ} (ht : |t| ≤ (ν_val : ℝ)) :
    x_analytic t = Real.sqrt ((lam0 : ℝ) + t) := by
  rw [← x_analytic_sq_eq ht, Real.sqrt_sq (x_analytic_pos ht).le]

end Example77.Cert
