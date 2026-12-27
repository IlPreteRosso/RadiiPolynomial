import Mathlib.Topology.ContinuousMap.Bounded.Normed
import RadiiPolynomial.Analysis.Calculus.Duhamel
import RadiiPolynomial.Core.FixedPoint
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.Majorant
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.Statement

/-!
# Epitaxial growth on the torus: the fixed point

The state is `x : ℓ¹(ℤ², C_b(ℝ, ℂ))`, the family `x_k(t) = e^(α |k| t) |k|² h_k(t)`: the supremum in
time is inside the sum over `k`. At each time the family `u_k(t) = e^(-α |k| t) x_k(t)` lies in the
convolution algebra on `ℤ²`, where `exp` is taken. In the unknown `u` the equation is
`u_k' = -|k|⁴ (exp u)_k`, so for `k ≠ 0` it is `u_k' = f_k - |k|⁴ u_k` with
`f = -|k|⁴ (exp u - 1 - u)`, and the map of the fixed point is `RadiiPolynomial.duhamel` with the
rate `|k|⁴`. The estimate `norm_duhamel_le_exp_mul` keeps the decay rate `α |k| ≤ α |k|⁴`; the mode
`k = 0`, where both rates are zero, needs no separate treatment there.
-/

open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BoundedContinuousFunction

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

/-- Families with the supremum in time inside the sum. -/
abbrev St := lpOneAlg (ℤ × ℤ) (fun _ => ℝ →ᵇ ℂ)

/-! ### The weight -/

theorem absK_eq (k : ℤ × ℤ) : absK k = ‖(⟨k.1, k.2⟩ : ℂ)‖ := by
  rw [absK, Complex.norm_def, Complex.normSq_mk, sq, sq]

theorem absK_nonneg (k : ℤ × ℤ) : 0 ≤ absK k := Real.sqrt_nonneg _

theorem absK_zero : absK 0 = 0 := by simp [absK]

theorem absK_add_le (i j : ℤ × ℤ) : absK (i + j) ≤ absK i + absK j := by
  simp only [absK_eq]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
  apply Complex.ext <;> simp

theorem one_le_absK {k : ℤ × ℤ} (hk : k ≠ 0) : 1 ≤ absK k := by
  rw [absK, Real.one_le_sqrt]
  have h : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := by
    by_contra h
    have h1 := sq_nonneg k.1
    have h2 := sq_nonneg k.2
    exact hk (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by omega))
      (pow_eq_zero_iff two_ne_zero |>.1 (by omega)))
  exact_mod_cast h

/-- The gain of four derivatives: `α |k| ≤ α |k|^4` on the integers. -/
theorem rate_le {α : ℝ} (hα : 0 ≤ α) (k : ℤ × ℤ) : α * absK k ≤ α * absK k ^ 4 := by
  refine mul_le_mul_of_nonneg_left ?_ hα
  by_cases hk : k = 0
  · simp [hk, absK_zero]
  · exact le_self_pow₀ (one_le_absK hk) (by norm_num)

/-- The decay `e^(-α |k| t)`. -/
def wt (α t : ℝ) (k : ℤ × ℤ) : ℝ := Real.exp (-(α * absK k * max t 0))

theorem decayWeight_wt {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : DecayWeight (wt α t) where
  pos _ := Real.exp_pos _
  zero := by simp [wt, absK_zero]
  mul_le i j := by
    rw [wt, wt, wt, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (absK_add_le i j) (mul_nonneg hα (le_max_right t 0))
    linarith

theorem wt_le_one {α : ℝ} (hα : 0 ≤ α) (t : ℝ) (k : ℤ × ℤ) : wt α t k ≤ 1 := by
  rw [wt, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (mul_nonneg hα (absK_nonneg k)) (le_max_right t 0)

/-! ### Reading a state at a time -/

section Read

variable {α : ℝ} (hα : 0 ≤ α)

theorem norm_read_le (x : St) (t : ℝ) (k : ℤ × ℤ) :
    ‖((wt α t k : ℝ) : ℂ) * x k t‖ ≤ wt α t k * ‖x k‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r := wt α t k) (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left ((x k).norm_coe_le_norm t) (Real.exp_pos _).le

include hα in
theorem norm_read_le' (x : St) (t : ℝ) (k : ℤ × ℤ) :
    ‖((wt α t k : ℝ) : ℂ) * x k t‖ ≤ ‖x k‖ :=
  (norm_read_le x t k).trans (mul_le_of_le_one_left (norm_nonneg _) (wt_le_one hα t k))

/-- The coefficients at time `t`, in the convolution algebra. -/
def rd (x : St) (t : ℝ) : Alg (ℤ × ℤ) ℂ :=
  WeightedLp.ofRaw (fun k => ((wt α t k : ℝ) : ℂ) * x k t)
    (((summable_norm x).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_read_le' hα x t)).congr
      fun _ => (mul_one _).symm)

/-- The suprema in time, in the real convolution algebra. -/
def ab (x : St) : Alg (ℤ × ℤ) ℝ :=
  WeightedLp.ofRaw (fun k => ‖x k‖)
    ((summable_norm x).congr fun k => ((mul_one _).trans (norm_norm (x k))).symm)

theorem norm_ab (x : St) : ‖ab x‖ = ‖x‖ := by
  rw [WeightedLp.norm_symbol_eq, norm_eq_tsum]
  exact tsum_congr fun k => (mul_one _).trans (norm_norm (x k))

theorem dom_rd (x : St) (t : ℝ) : Dom (wt α t) (rd hα x t) (ab x) := norm_read_le x t

theorem rd_sub (x y : St) (t : ℝ) : rd hα x t - rd hα y t = rd hα (x - y) t := by
  apply ext_toRealSeq
  funext k
  rw [toRealSeq_sub, Pi.sub_apply]
  exact (mul_sub _ _ _).symm

theorem continuous_wt (k : ℤ × ℤ) : Continuous fun t => wt α t k := by unfold wt; fun_prop

theorem continuous_rd (x : St) : Continuous (rd hα x) := by
  have e : rd hα x = fun t => ∑' k, (((wt α t k : ℝ) : ℂ) * x k t) •
      (single k (1 : ℂ) : Alg (ℤ × ℤ) ℂ) := funext fun t =>
    ((hasSum_single (rd hα x t)).congr_fun fun k => (single_smul k _).symm).tsum_eq.symm
  rw [e]
  refine continuous_tsum (fun k => ?_) (summable_norm x) fun k t => ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_wt k)).mul (x k).continuous).smul
      continuous_const
  · rw [norm_smul, norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight,
      mul_one]
    exact norm_read_le' hα x t k

/-- The nonlinear terms of degree at least 2. -/
def nl (x : St) (k : ℤ × ℤ) (t : ℝ) : ℂ := toRealSeq (G (rd hα x t)) k

theorem continuous_nl (x : St) (k : ℤ × ℤ) : Continuous (nl hα x k) :=
  (coeffCLM (𝕜 := ℂ) k : Alg (ℤ × ℤ) ℂ →L[ℂ] ℂ).continuous.comp
    (continuous_G.comp (continuous_rd hα x))

theorem norm_nl_le (x : St) (k : ℤ × ℤ) (t : ℝ) :
    ‖nl hα x k t‖ ≤ wt α t k * toRealSeq (majG (ab x)) k :=
  dom_G (decayWeight_wt hα t) (dom_rd hα x t) k

include hα in
theorem majG_nonneg (x : St) (k : ℤ × ℤ) : 0 ≤ toRealSeq (majG (ab x)) k :=
  (dom_G (decayWeight_wt hα 0) (dom_rd hα x 0)).nonneg (decayWeight_wt hα 0).pos k

theorem dom_nl_sub (x y : St) (t : ℝ) :
    Dom (wt α t) (G (rd hα x t) - G (rd hα y t)) (majD (ab x) (ab y) (ab (x - y))) :=
  dom_G_sub (decayWeight_wt hα t) (dom_rd hα x t) (dom_rd hα y t)
    (by rw [rd_sub]; exact dom_rd hα _ t)

include hα in
theorem majD_nonneg (x y : St) (k : ℤ × ℤ) :
    0 ≤ toRealSeq (majD (ab x) (ab y) (ab (x - y))) k :=
  (dom_nl_sub hα x y 0).nonneg (decayWeight_wt hα 0).pos k

/-! ### The Duhamel map -/

/-- The right side of the equation of one mode without its linear part, `-|k|⁴ (G u)_k`. -/
def rhs (x : St) (k : ℤ × ℤ) (t : ℝ) : ℂ := -((absK k ^ 4 : ℝ) : ℂ) * nl hα x k t

theorem continuous_rhs (x : St) (k : ℤ × ℤ) : Continuous (rhs hα x k) :=
  continuous_const.mul (continuous_nl hα x k)

/-- The Duhamel map in weighted coordinates, one coefficient. -/
def tc (u0 : ℤ × ℤ → ℂ) (x : St) (k : ℤ × ℤ) (t : ℝ) : ℂ :=
  ((Real.exp (α * absK k * max t 0) : ℝ) : ℂ) *
    duhamel ((absK k ^ 4 : ℝ) : ℂ) (u0 k) (rhs hα x k) (max t 0)

theorem continuous_tc (u0 : ℤ × ℤ → ℂ) (x : St) (k : ℤ × ℤ) : Continuous (tc hα u0 x k) :=
  (Continuous.comp Complex.continuous_ofReal (by fun_prop)).mul
    ((continuous_duhamel _ _ (continuous_rhs hα x k).intervalIntegrable).comp
      (continuous_id.max continuous_const))

include hα in
/-- The estimate of one mode: the factor `1 / (1 - α)`, uniformly in `k`. -/
theorem norm_exp_mul_duhamel_le (h1 : α < 1) (b : ℂ) {f : ℝ → ℂ} (k : ℤ × ℤ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ s, ‖f s‖ ≤ absK k ^ 4 * (wt α s k * C)) (t : ℝ) :
    ‖((Real.exp (α * absK k * max t 0) : ℝ) : ℂ) *
      duhamel ((absK k ^ 4 : ℝ) : ℂ) b f (max t 0)‖ ≤ ‖b‖ + C / (1 - α) := by
  have hβ : 0 < 1 - α := sub_pos.2 h1
  have hl : 0 ≤ absK k ^ 4 := by positivity
  have hK : 0 ≤ C / (1 - α) := div_nonneg hC hβ.le
  have h := norm_duhamel_le_exp_mul ((absK k ^ 4 : ℝ) : ℂ) b (f := f) (m := α * absK k)
    ((rate_le hα k).trans (mul_le_of_le_one_left hl h1.le)) hK (le_max_right t 0) fun s hs => by
      refine (hb s).trans ?_
      have e : absK k ^ 4 * (wt α s k * C) =
          (1 - α) * absK k ^ 4 * (C / (1 - α)) * Real.exp (-(α * absK k * s)) := by
        rw [wt, max_eq_left hs.1.le]
        field_simp
      rw [e]
      gcongr
      change _ ≤ absK k ^ 4 - α * absK k
      linarith [rate_le hα k]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem norm_neg_rate_mul (k : ℤ × ℤ) (z : ℂ) :
    ‖-((absK k ^ 4 : ℝ) : ℂ) * z‖ = absK k ^ 4 * ‖z‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_tc_le (h1 : α < 1) (u0 : ℤ × ℤ → ℂ) (x : St) (k : ℤ × ℤ) (t : ℝ) :
    ‖tc hα u0 x k t‖ ≤ ‖u0 k‖ + toRealSeq (majG (ab x)) k / (1 - α) :=
  norm_exp_mul_duhamel_le hα h1 _ k (majG_nonneg hα x k) (fun s => (norm_neg_rate_mul k _).trans_le
    (mul_le_mul_of_nonneg_left (norm_nl_le hα x k s) (by positivity))) t

theorem norm_tc_sub_le (h1 : α < 1) (u0 : ℤ × ℤ → ℂ) (x y : St) (k : ℤ × ℤ) (t : ℝ) :
    ‖tc hα u0 x k t - tc hα u0 y k t‖ ≤
      toRealSeq (majD (ab x) (ab y) (ab (x - y))) k / (1 - α) := by
  rw [tc, tc, ← mul_sub, duhamel_sub _ _ _ ((continuous_rhs hα x k).intervalIntegrable _ _)
    ((continuous_rhs hα y k).intervalIntegrable _ _), sub_self]
  refine (norm_exp_mul_duhamel_le hα h1 0 k (majD_nonneg hα x y k) (fun s => ?_) t).trans_eq
    (by rw [norm_zero, zero_add])
  rw [rhs, rhs, ← mul_sub, norm_neg_rate_mul]
  have h := dom_nl_sub hα x y s k
  rw [toRealSeq_sub, Pi.sub_apply] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable (h1 : α < 1) {u0 : ℤ × ℤ → ℂ} (hu : Summable fun k => ‖u0 k‖)

theorem summable_bound (b : Alg (ℤ × ℤ) ℝ) {v : ℤ × ℤ → ℂ} (hv : Summable fun k => ‖v k‖) :
    Summable fun k => ‖v k‖ + toRealSeq b k / (1 - α) :=
  hv.add ((summable_coeff b).of_norm.div_const _)

/-- One coefficient of the Duhamel map as a bounded continuous function. -/
def tb (u0 : ℤ × ℤ → ℂ) (x : St) (k : ℤ × ℤ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (tc hα u0 x k) (continuous_tc hα u0 x k)
    (‖u0 k‖ + toRealSeq (majG (ab x)) k / (1 - α)) (norm_tc_le hα h1 u0 x k)

include hα h1 in
theorem bound_nonneg (x : St) (k : ℤ × ℤ) :
    0 ≤ ‖u0 k‖ + toRealSeq (majG (ab x)) k / (1 - α) :=
  add_nonneg (norm_nonneg _) (div_nonneg (majG_nonneg hα x k) (sub_pos.2 h1).le)

theorem norm_tb_le (x : St) (k : ℤ × ℤ) :
    ‖tb hα h1 u0 x k‖ ≤ ‖u0 k‖ + toRealSeq (majG (ab x)) k / (1 - α) :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (bound_nonneg hα h1 x k) _

/-- The Duhamel map. -/
def T (x : St) : St :=
  mkOf (tb hα h1 u0 x) ((summable_bound (majG (ab x)) hu).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_tb_le hα h1 x))

theorem T_apply (x : St) (k : ℤ × ℤ) (t : ℝ) : T hα h1 hu x k t = tc hα u0 x k t := rfl

theorem tsum_coeff_le (b : Alg (ℤ × ℤ) ℝ) : ∑' k, toRealSeq b k ≤ ‖b‖ := by
  rw [WeightedLp.norm_symbol_eq]
  exact (summable_coeff b).of_norm.tsum_le_tsum
    (fun k => (Real.le_norm_self _).trans_eq (mul_one _).symm) (WeightedLp.memL1v_rawSymbol b)

theorem norm_T_le (x : St) :
    ‖T hα h1 hu x‖ ≤ ∑' k, ‖u0 k‖ + ‖majG (ab x)‖ / (1 - α) := by
  have hb := (summable_coeff (majG (ab x))).of_norm
  rw [T, norm_mkOf]
  refine (Summable.tsum_le_tsum (norm_tb_le hα h1 x)
    ((summable_bound (majG (ab x)) hu).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_tb_le hα h1 x)) (summable_bound _ hu)).trans ?_
  rw [hu.tsum_add (hb.div_const _), tsum_div_const]
  have := div_le_div_of_nonneg_right (tsum_coeff_le (majG (ab x))) (sub_pos.2 h1).le
  linarith

theorem norm_T_sub_le (x y : St) :
    ‖T hα h1 hu x - T hα h1 hu y‖ ≤ ‖majD (ab x) (ab y) (ab (x - y))‖ / (1 - α) := by
  have hb := (summable_coeff (majD (ab x) (ab y) (ab (x - y)))).of_norm
  rw [norm_eq_tsum]
  refine (Summable.tsum_le_tsum (fun k => ?_) (summable_norm _) (hb.div_const (1 - α))).trans ?_
  · refine (BoundedContinuousFunction.norm_le
      (div_nonneg (majD_nonneg hα x y k) (sub_pos.2 h1).le)).2 fun t => ?_
    exact norm_tc_sub_le hα h1 u0 x y k t
  · rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (tsum_coeff_le _) (sub_pos.2 h1).le

/-- **The fixed point** for data of size at most `(1 - α) / (2 (2 - α))`. -/
theorem exists_fixed (hsize : ∑' k, ‖u0 k‖ ≤ dataBound α) : ∃ x : St, T hα h1 hu x = x := by
  have hβ : 0 < 1 - α := sub_pos.2 h1
  have h2 : 0 < 2 - α := by linarith
  set ρ : ℝ := (1 - α) / (2 - α) with hρ
  have hρ0 : 0 < ρ := div_pos hβ h2
  have hρ1 : ρ < 1 := (div_lt_one h2).2 (by linarith)
  have e1 : 1 - ρ = 1 / (2 - α) := by rw [hρ]; field_simp; ring
  have hdata : dataBound α = ρ / 2 := by rw [dataBound, hρ]; field_simp
  have hself : ρ ^ 2 / (2 * (1 - ρ)) / (1 - α) = ρ / 2 := by
    rw [e1, hρ]; field_simp
  have hq : (Real.exp ρ - 1) / (1 - α) < 1 := by
    rw [div_lt_one hβ]
    have h := Real.exp_bound_div_one_sub_of_interval' hρ0 hρ1
    rw [e1, one_div_one_div] at h
    linarith
  have hmem {x : St} (hx : x ∈ Metric.closedBall (0 : St) ρ) : ‖ab x‖ ≤ ρ :=
    (norm_ab x).trans_le (mem_closedBall_zero_iff.1 hx)
  obtain ⟨x, -, hx, -⟩ := exists_fixedPoint_of_mapsTo (T := T hα h1 hu)
    (s := Metric.closedBall (0 : St) ρ) (U := Metric.closedBall (0 : St) ρ)
    (q := (Real.exp ρ - 1) / (1 - α)) subset_rfl Metric.isClosed_closedBall.isComplete
    ⟨0, Metric.mem_closedBall_self hρ0.le⟩
    (fun x hx => by
      rw [mem_closedBall_zero_iff]
      have h := div_le_div_of_nonneg_right (norm_majG_le (hmem hx) hρ1) hβ.le
      rw [hself] at h
      linarith [norm_T_le hα h1 hu x, hdata ▸ hsize])
    (fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div]
      refine (norm_T_sub_le hα h1 hu x y).trans (div_le_div_of_nonneg_right ?_ hβ.le)
      rw [← norm_ab (x - y)]
      exact norm_majD_le (hmem hx) (hmem hy)) hq
  exact ⟨x, hx⟩

end Read

end RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

end
