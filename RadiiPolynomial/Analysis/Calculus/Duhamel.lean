import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation `x' = f - l x` with a constant rate, and its Duhamel formula

Let `l` be a real or complex number, `b` an element of a normed space `E` and `f : ℝ → E`. This file
is about one function of time,

`duhamel l b f t = exp (-t l) • (b + ∫ s in 0..t, exp (s l) • f s)`,

and its relation to the equation `x' = f - l x` with `x 0 = b`. The rate `l` may have a real part of
either sign and may be zero. No sequence space is used.

**The equation and its formula are equivalent.** For complete `E` and `0 ≤ T`, let `f` be integrable
on `[0, T]` and continuous on `(0, T)`. Then `eqOn_duhamel_iff` identifies `g = duhamel l b f` on
`[0, T]` with `g 0 = b`, continuity of `g` on `[0, T]` and `g' = f - l g` throughout `(0, T)`.

Two separate results over complete `E` also apply under other hypotheses.

* `hasDerivAt_duhamel` gives derivative `f t - l • duhamel l b f t` at `t` of either sign if `f` is
  integrable from `0` to `t`, strongly measurable at `𝓝 t` and continuous at `t`.
* `eqOn_duhamel` identifies `g` on `[0, T]` with the formula starting at `g 0` if `g` is continuous
  on `[0, T]`, `f` is integrable there and `g` has right derivative `f s - l • g s` at each
  `s ∈ (0, T)`.

`duhamel_apply_zero` gives the initial value. For integrable inputs `duhamel_sub` subtracts two
formulas with the same rate. `continuous_duhamel` gives continuity for locally integrable forcing.

The estimates are the last section, and nothing above uses them:

* `norm_duhamel_le` bounds the formula at `t ≥ 0` if `‖f s‖ ≤ (re l - m) K exp (-m s)` on `(0, t]`.
  The bound is `exp (-(re l) t) ‖b‖ + K (exp (-m t) - exp (-(re l) t))`. It needs no sign of
  `re l`, `m`, `K` or `re l - m`.
* `norm_duhamel_le_exp_mul` then gives `exp (-m t) (‖b‖ + K)` if `m ≤ re l` and `0 ≤ K`.

For a bound `C exp (-m s)` and a positive gap take `K = C / (re l - m)`. At resonance this forcing
bound need not give a uniform bound after multiplication by `exp (m t)`. For real `l = m`, `b = 0`
and `f s = exp (-m s)`, the formula equals `t exp (-m t)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace RadiiPolynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem continuous_exp_smul (l : 𝕜) : Continuous fun s : ℝ => NormedSpace.exp (s • l) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const l s).continuousAt

private theorem intervalIntegrable_exp_smul (l : 𝕜) {f : ℝ → E} {a t : ℝ}
    (hf : IntervalIntegrable f volume a t) :
    IntervalIntegrable (fun s : ℝ => NormedSpace.exp (s • l) • f s) volume a t :=
  hf.continuousOn_smul (continuous_exp_smul l).continuousOn

private theorem exp_neg_smul_exp_smul (l : 𝕜) (t : ℝ) (x : E) :
    NormedSpace.exp (t • -l) • NormedSpace.exp (t • l) • x = x := by
  rw [smul_smul, ← NormedSpace.exp_add, smul_neg, neg_add_cancel, NormedSpace.exp_zero, one_smul]

variable [NormedSpace ℝ E]

/-! ### The formula and the equation -/

/-- **The Duhamel formula** for `x' = f - l x` with `x 0 = b`:
`exp (-t l) • (b + ∫ s in 0..t, exp (s l) • f s)`. -/
def duhamel (l : 𝕜) (b : E) (f : ℝ → E) (t : ℝ) : E :=
  NormedSpace.exp (t • -l) • (b + ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • l) • f s)

/-- The value at time zero is the initial value. -/
@[simp] theorem duhamel_apply_zero (l : 𝕜) (b : E) (f : ℝ → E) : duhamel l b f 0 = b := by
  simp [duhamel]

/-- For inputs integrable from 0 to the time of evaluation, subtracting two Duhamel formulas
with the same rate subtracts their initial values and forcing terms. -/
theorem duhamel_sub (l : 𝕜) (b c : E) {f g : ℝ → E} {t : ℝ} (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) :
    duhamel l b f t - duhamel l c g t = duhamel l (b - c) (fun s => f s - g s) t := by
  simp only [duhamel, smul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_exp_smul l hf)
    (intervalIntegrable_exp_smul l hg), ← smul_sub, add_sub_add_comm]

/-- The formula is continuous in time if `f` is integrable on every bounded interval. -/
theorem continuous_duhamel (l : 𝕜) (b : E) {f : ℝ → E}
    (hf : ∀ r s, IntervalIntegrable f volume r s) : Continuous (duhamel l b f) :=
  (continuous_exp_smul (-l)).smul (continuous_const.add (intervalIntegral.continuous_primitive
    (fun r s => intervalIntegrable_exp_smul l (hf r s)) 0))

section Equation

variable [CompleteSpace E]

/-- For complete `E`, if `f` is integrable from `0` to `t`, strongly measurable at `𝓝 t` and
continuous at `t`, the formula has derivative `f t - l • duhamel l b f t` at `t`. -/
theorem hasDerivAt_duhamel (l : 𝕜) (b : E) {f : ℝ → E} {t : ℝ}
    (hi : IntervalIntegrable f volume 0 t) (hm : StronglyMeasurableAtFilter f (𝓝 t))
    (hc : ContinuousAt f t) : HasDerivAt (duhamel l b f) (f t - l • duhamel l b f t) t := by
  obtain ⟨s, hs, hms⟩ := hm
  have hx := continuous_exp_smul l
  have h := (hasDerivAt_exp_smul_const (-l) t).smul
    ((intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_exp_smul l hi)
      ⟨s, hs, hx.aestronglyMeasurable.smul hms⟩ (hx.continuousAt.smul hc)).const_add b)
  refine h.congr_deriv ?_
  rw [exp_neg_smul_exp_smul, duhamel, smul_smul, mul_neg, neg_smul, mul_comm l, sub_eq_add_neg]

/-- For complete `E`, let `g` be continuous on `[0, T]` and `f` integrable there. If `g` has right
derivative `f s - l • g s` at each `s ∈ (0, T)`, then `g` is the Duhamel formula with the initial
value `g 0` on all of `[0, T]`. -/
theorem eqOn_duhamel (l : 𝕜) {f g : ℝ → E} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hf : IntervalIntegrable f volume 0 T)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivWithinAt g (f s - l • g s) (Ioi s) s) :
    EqOn g (duhamel l (g 0) f) (Icc 0 T) := by
  intro t ht
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivWithinAt (fun s : ℝ => NormedSpace.exp (s • l) • g s)
      (NormedSpace.exp (s • l) • f s) (Ioi s) s := by
    refine ((hasDerivAt_exp_smul_const l s).hasDerivWithinAt.smul
      (hd s ⟨hs.1, hs.2.trans_le ht.2⟩)).congr_deriv ?_
    rw [smul_sub, smul_smul, sub_add_cancel]
  rw [duhamel, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun s : ℝ => NormedSpace.exp (s • l) • g s) ht.1
    ((continuous_exp_smul l).continuousOn.smul (hg.mono (Icc_subset_Icc_right ht.2))) hD
    (intervalIntegrable_exp_smul l (hf.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))))]
  simp only [zero_smul, NormedSpace.exp_zero, one_smul, add_sub_cancel, exp_neg_smul_exp_smul]

/-- For complete `E` and `0 ≤ T`, let `f` be integrable on `[0, T]` and continuous on `(0, T)`.
Then `g` is the Duhamel formula starting at `b` on `[0, T]` if and only if `g 0 = b`, `g` is
continuous on `[0, T]` and `g' = f - l • g` on `(0, T)`. -/
theorem eqOn_duhamel_iff (l : 𝕜) {b : E} {f g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable f volume 0 T) (hc : ContinuousOn f (Ioo 0 T)) :
    EqOn g (duhamel l b f) (Icc 0 T) ↔ g 0 = b ∧ ContinuousOn g (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt g (f t - l • g t) t := by
  refine ⟨fun h => ⟨(h (left_mem_Icc.2 hT)).trans (duhamel_apply_zero l b f), ?_,
    fun t ht => ?_⟩, ?_⟩
  · exact ((continuous_exp_smul (-l)).continuousOn.smul (continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_exp_smul l hi)
        left_mem_uIcc).mono Icc_subset_uIcc))).congr h
  · have ht' := Ioo_subset_Icc_self ht
    rw [h ht']
    exact (hasDerivAt_duhamel l b (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht')))
      ⟨Ioc 0 T, Ioc_mem_nhds ht.1 ht.2, hi.1.aestronglyMeasurable⟩
      (hc.continuousAt (Ioo_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq
        (h.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))
  · rintro ⟨rfl, hg, hd⟩
    exact eqOn_duhamel l hg hi fun s hs => (hd s hs).hasDerivWithinAt

end Equation

/-! ### The estimates -/

private theorem norm_exp (z : 𝕜) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 (RCLike.ofReal_injective (K := 𝕜) ?_)
  rw [RCLike.ofReal_pow, ← RCLike.mul_conj, ← RCLike.star_def, NormedSpace.star_exp,
    ← NormedSpace.exp_add, RCLike.star_def, RCLike.add_conj, sq, ← Real.exp_add, ← two_mul,
    Real.exp_eq_exp_ℝ, ← RCLike.algebraMap_eq_ofReal, NormedSpace.algebraMap_exp_comm,
    map_mul, map_ofNat]

/-- For `t ≥ 0`, a bound of `f` by `(re l - m) K exp (-m s)` on `(0, t]` bounds the Duhamel formula
at `t` by the solution of `y' = (re l - m) K exp (-m s) - (re l) y`, `y 0 = ‖b‖`. -/
theorem norm_duhamel_le (l : 𝕜) (b : E) {f : ℝ → E} {m K t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ (RCLike.re l - m) * K * Real.exp (-(m * s))) :
    ‖duhamel l b f t‖ ≤ Real.exp (-(RCLike.re l * t)) * ‖b‖ +
      K * (Real.exp (-(m * t)) - Real.exp (-(RCLike.re l * t))) := by
  have hF (s : ℝ) : HasDerivAt (fun s => K * Real.exp ((RCLike.re l - m) * s))
      (K * (Real.exp ((RCLike.re l - m) * s) * ((RCLike.re l - m) * 1))) s :=
    ((hasDerivAt_id s).const_mul _).exp.const_mul K
  have hF' : Continuous fun s : ℝ =>
      K * (Real.exp ((RCLike.re l - m) * s) * ((RCLike.re l - m) * 1)) := by fun_prop
  have hI : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp (s • l) • f s‖ ≤
      K * Real.exp ((RCLike.re l - m) * t) - K := by
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs => ?_)
      (hF'.intervalIntegrable 0 t)).trans_eq ?_
    · rw [norm_smul, norm_exp, RCLike.smul_re]
      refine (mul_le_mul_of_nonneg_left (hf s hs) (Real.exp_pos _).le).trans_eq ?_
      rw [show (RCLike.re l - m) * s = s * RCLike.re l + -(m * s) by ring, Real.exp_add]
      ring
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
        (hF'.intervalIntegrable 0 t)]
      simp
  rw [duhamel, norm_smul, norm_exp, RCLike.smul_re, map_neg,
    show t * -RCLike.re l = -(RCLike.re l * t) by ring]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right hI _))
    (Real.exp_pos _).le).trans_eq ?_
  rw [show -(m * t) = -(RCLike.re l * t) + (RCLike.re l - m) * t by ring, Real.exp_add]
  ring

/-- For `t ≥ 0`, `0 ≤ K` and `m ≤ re l`, the bound above gives `exp (-m t) (‖b‖ + K)`.
At `m = re l` the hypothesis says that `f` is zero on `(0, t]`. -/
theorem norm_duhamel_le_exp_mul (l : 𝕜) (b : E) {f : ℝ → E} {m K t : ℝ} (hm : m ≤ RCLike.re l)
    (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ (RCLike.re l - m) * K * Real.exp (-(m * s))) :
    ‖duhamel l b f t‖ ≤ Real.exp (-(m * t)) * (‖b‖ + K) := by
  have h : Real.exp (-(RCLike.re l * t)) ≤ Real.exp (-(m * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hm ht))
  refine (norm_duhamel_le l b ht hf).trans ?_
  rw [mul_add, mul_comm K, sub_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg b))
    (sub_le_self _ (mul_nonneg (Real.exp_pos _).le hK))

end RadiiPolynomial

end
