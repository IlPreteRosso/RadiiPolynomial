import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A simple zero obstructs a Taylor square

The normalized second Chebyshev polynomial of the second kind gives a quadratic
whose perturbation of one has a simple zero inside the Taylor disc.
-/

namespace RadiiPolynomial.Examples.CertificationRoutes

open l1Weighted Filter Topology

/-- No Taylor square root exists once the weight disc contains the simple zero
at `i √15 / 2`. The product in this statement is Cauchy convolution. -/
theorem no_taylor_square (ν : PosReal) (h : Real.sqrt 15 / 2 < (ν : ℝ)) :
    ¬ ∃ x : l1Weighted ν, x * x = 1 + (1 / 16 : ℝ) •
      ((4 : ℝ) • ((lpOneAlg.single 1 (1 : ℝ) : l1Weighted ν) * lpOneAlg.single 1 (1 : ℝ)) - 1) := by
  rintro ⟨x, hx⟩
  let z : ℂ := Complex.I * Real.sqrt 15 / 2
  have hz : ‖z‖ < (ν : ℝ) := by
    simpa [z, norm_div, norm_mul, Real.norm_eq_abs, abs_of_nonneg] using h
  have hz2 : z * z = -(15 / 4 : ℂ) := by
    have hs : (↑(Real.sqrt 15) : ℂ) ^ 2 = 15 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
    calc
      z * z = Complex.I ^ 2 * (↑(Real.sqrt 15) : ℂ) ^ 2 / 4 := by unfold z; ring
      _ = _ := by rw [hs, Complex.I_sq]; ring
  have eqn (t : ℂ) (ht : ‖t‖ < (ν : ℝ)) :
      complexEval x t * complexEval x t = (t * t) / 4 + 15 / 16 := by
    rw [complexEval_eq_evalC x t ht.le, ← map_mul, hx, map_add, map_one, map_smul,
      map_sub, map_smul, map_mul, evalC_gen, map_one, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hzero : complexEval x z = 0 := by
    apply mul_self_eq_zero.mp
    rw [eqn z hz, hz2]
    norm_num
  have dx := hasDerivAt_complexEval x hz
  have ds := (dx.mul dx).congr_of_eventuallyEq (show
      (fun t : ℂ => t * t / 4 + 15 / 16) =ᶠ[𝓝 z] (fun t => complexEval x t * complexEval x t) from by
        filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hz] with t ht
        exact (eqn t ht).symm)
  have dp := (((hasDerivAt_id' z).mul (hasDerivAt_id' z)).div_const 4).add_const (15 / 16)
  have bad := (ds.unique dp).symm
  rw [hzero, mul_zero, zero_mul, add_zero, one_mul, mul_one, ← two_mul,
    div_eq_zero_iff] at bad
  have : z = 0 := by simpa using bad
  rw [this] at hz2
  norm_num at hz2

/-- Even agreement on the real interval is impossible for a Taylor expansion
with absolutely summable coefficients at radius two. -/
theorem no_taylor_branch : ¬ ∃ a : ℕ → ℝ, Summable (fun n => |a n| * (2 : ℝ)^n) ∧
    ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n => a n * t^n) (Real.sqrt (1 + (4 * t^2 - 1)/16)) := by
  rintro ⟨a, ha, hval⟩
  let ν : PosReal := ⟨2, by norm_num⟩
  let x : l1Weighted ν := l1Weighted.mk a ((mem_iff a).mpr ha)
  have hvν : Real.sqrt 15 / 2 < (ν : ℝ) := by
    change Real.sqrt 15 / 2 < 2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  refine no_taylor_square ν hvν ⟨x, ?_⟩
  apply l1Weighted.ext
  apply congrFun
  apply FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
  apply (hasFPowerSeriesOnBall_eval _).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesOnBall_eval _).hasFPowerSeriesAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have htν : |t| ≤ (ν : ℝ) := ht.le.trans (by change (1 : ℝ) ≤ 2; norm_num)
  have hv : eval x t = _ := (hval t ht.le).tsum_eq
  rw [← eval_mul x x htν, hv, ← sq, Real.sq_sqrt (by nlinarith [sq_nonneg t]),
    ← aeval_of_norm_le_apply_real t htν, map_add, map_one, map_smul, map_sub, map_smul,
    map_mul, aeval_of_norm_le_gen, map_one, smul_eq_mul, smul_eq_mul]
  ring

end RadiiPolynomial.Examples.CertificationRoutes
