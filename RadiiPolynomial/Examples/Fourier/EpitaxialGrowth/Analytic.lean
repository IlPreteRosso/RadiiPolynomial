import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.Coefficients
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.FixedPoint

/-!
# Epitaxial growth on the torus: solutions for all time in a weighted norm

David M. Ambrose, *The radius of analyticity for solutions to a problem in epitaxial growth on the
torus*, arXiv:1807.01740v1 (4 July 2018).

`epitaxial_global_solution` reads the fixed point as a solution. Evaluation at a point `x` is a
character of the convolution algebra, so the exponential of the algebra is the exponential of the
function (`fourierCoef_exp`); the equation of one coefficient is `eqOn_duhamel_iff`; the mode
`k = 0` is constant and equal to zero.
-/

open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

/-- Evaluation at a point of the plane, a character of the convolution algebra. -/
def ev (x : ℝ × ℝ) : Alg (ℤ × ℤ) ℂ →A[ℂ] ℂ :=
  charEval unitWeight (fun k => wave k x) (wave_zero x) (fun j k => wave_add j k x)
    fun k => (norm_wave k x).le

theorem ev_apply (x : ℝ × ℝ) (a : Alg (ℤ × ℤ) ℂ) : ev x a = ∑' k, toRealSeq a k * wave k x := by
  rw [ev, charEval, liftAlgHom_apply, liftCLM_apply]
  rfl

/-- The Fourier coefficients of `exp (sum_k a_k exp (i k.x))` are the coefficients of the
exponential in the convolution algebra. -/
theorem fourierCoef_exp (a : Alg (ℤ × ℤ) ℂ) (k : ℤ × ℤ) :
    fourierCoef (fun x => Complex.exp (∑' j, toRealSeq a j * wave j x)) k =
      toRealSeq (NormedSpace.exp a) k := by
  rw [← fourierCoef_tsum (summable_coeff (NormedSpace.exp a)) k]
  congr 1
  funext x
  rw [← ev_apply, ← ev_apply, NormHelpers.map_exp_of_continuous (ev x) (map_continuous (ev x)) a,
    Complex.exp_eq_exp_ℂ]

theorem coeff_exp {k : ℤ × ℤ} (hk : k ≠ 0) (a : Alg (ℤ × ℤ) ℂ) :
    toRealSeq (NormedSpace.exp a) k = toRealSeq a k + toRealSeq (G a) k := by
  have h1 : toRealSeq (1 : Alg (ℤ × ℤ) ℂ) k = 0 := by
    rw [one_eq_single_zero, toRealSeq_single]; simp [hk]
  rw [G, toRealSeq_sub, toRealSeq_sub, Pi.sub_apply, Pi.sub_apply, h1]
  ring

section Return

variable {α : ℝ} (hα : 0 ≤ α) (h1 : α < 1) {h0 : ℤ × ℤ → ℂ}

/-- The data in the unknown `|k|^2 h_k`. -/
def data (h0 : ℤ × ℤ → ℂ) (k : ℤ × ℤ) : ℂ := ((absK k ^ 2 : ℝ) : ℂ) * h0 k

theorem norm_data (k : ℤ × ℤ) : ‖data h0 k‖ = absK k ^ 2 * ‖h0 k‖ := by
  rw [data, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The coefficients of the solution. -/
def sol (α : ℝ) (x : St) (k : ℤ × ℤ) (t : ℝ) : ℂ :=
  if k = 0 then 0 else (((absK k ^ 2 : ℝ) : ℂ))⁻¹ * (((wt α t k : ℝ) : ℂ) * x k t)

theorem absK_sq_ne {k : ℤ × ℤ} (hk : k ≠ 0) : ((absK k ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (pow_ne_zero _ (zero_lt_one.trans_le (one_le_absK hk)).ne')

variable (hu : Summable fun k => ‖data h0 k‖) {x : St} (hx : T hα h1 hu x = x)

include hx in
/-- The fixed point equation at one coefficient. -/
theorem read_eq (k : ℤ × ℤ) (t : ℝ) : ((wt α t k : ℝ) : ℂ) * x k t =
    duhamel ((absK k ^ 4 : ℝ) : ℂ) (data h0 k) (rhs hα x k) (max t 0) := by
  conv_lhs => rw [← hx]
  rw [T_apply, tc, ← mul_assoc, ← Complex.ofReal_mul, wt, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

include hx in
theorem mul_sol (k : ℤ × ℤ) (t : ℝ) :
    ((absK k ^ 2 : ℝ) : ℂ) * sol α x k t = toRealSeq (rd hα x t) k := by
  change _ = ((wt α t k : ℝ) : ℂ) * x k t
  by_cases hk : k = 0
  · rw [read_eq hα h1 hu hx, hk]
    simp [absK_zero, data, rhs, duhamel]
  · rw [sol, ite_eq_right hk, mul_inv_cancel_left₀ (absK_sq_ne hk)]

theorem continuous_sol (k : ℤ × ℤ) : Continuous (sol α x k) := by
  unfold sol
  by_cases hk : k = 0
  · simpa only [ite_eq_left hk] using continuous_const
  · simp only [ite_eq_right hk]
    exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_wt k)).mul (x k).continuous)

include hx in
theorem expNegLaplace_sol (t : ℝ) (k : ℤ × ℤ) : fourierCoef (expNegLaplace (sol α x) t) k =
    toRealSeq (NormedSpace.exp (rd hα x t)) k := by
  have e : expNegLaplace (sol α x) t =
      fun y => Complex.exp (∑' j, toRealSeq (rd hα x t) j * wave j y) := by
    funext y
    simp only [expNegLaplace, mul_sol hα h1 hu hx]
  rw [e, fourierCoef_exp]

include hx in
theorem isSolution (hz : h0 0 = 0) : IsSolution h0 (sol α x) := by
  refine ⟨fun k => ⟨(continuous_sol k).continuousOn, ?_⟩, fun t ht k => ?_⟩
  · by_cases hk : k = 0
    · rw [sol, ite_eq_left hk, hk, hz]
    · rw [sol, ite_eq_right hk, read_eq hα h1 hu hx, max_self, duhamel_apply_zero, data]
      exact inv_mul_cancel_left₀ (absK_sq_ne hk) _
  · rw [expNegLaplace_sol hα h1 hu hx]
    by_cases hk : k = 0
    · subst hk
      have e : sol α x 0 = fun _ => 0 := funext fun _ => ite_eq_left rfl
      rw [e, absK_zero]
      simpa using hasDerivAt_const t (0 : ℂ)
    · have hc := continuous_rhs hα x k
      have hd := ((eqOn_duhamel_iff ((absK k ^ 4 : ℝ) : ℂ) (T := t + 1) (by linarith)
        (hc.intervalIntegrable _ _) hc.continuousOn).1 fun s hs => (read_eq hα h1 hu hx k s).trans
          (congrArg _ (max_eq_left hs.1))).2.2 t ⟨ht, lt_add_one t⟩
      rw [show sol α x k = _ from funext fun _ => ite_eq_right hk]
      refine (hd.const_mul _).congr_deriv ?_
      have hr : toRealSeq (rd hα x t) k = ((wt α t k : ℝ) : ℂ) * x k t := rfl
      rw [coeff_exp hk, hr, inv_mul_eq_iff_eq_mul₀ (absK_sq_ne hk)]
      simp only [rhs, nl, smul_eq_mul]
      push_cast
      ring

theorem hasFiniteNorm (x : St) : HasFiniteNorm α (sol α x) := by
  have key (k : ℤ × ℤ) (hk : k ≠ 0) : ∀ v ∈ weightedValues α (sol α x) k,
      v ≤ (absK k ^ 2)⁻¹ * ‖x k‖ := by
    rintro v ⟨t, ht, rfl⟩
    have ht' : max t 0 = t := max_eq_left ht
    simp only [sol, ite_eq_right hk]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (r := wt α t k) (Real.exp_pos _).le,
      wt, ht', mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add]
    have e : α * t * absK k + -(α * absK k * t) = 0 := by ring
    rw [e, Real.exp_zero, one_mul]
    exact mul_le_mul_of_nonneg_left ((x k).norm_coe_le_norm t) (by positivity)
  have h0 (k : ℤ × ℤ) : 0 ≤ sSup (weightedValues α (sol α x) k) := Real.sSup_nonneg (by
    rintro v ⟨t, -, rfl⟩
    positivity)
  refine ⟨fun k hk => ⟨_, key k hk⟩, (summable_norm x).of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (h0 k)) fun k => ?_⟩
  by_cases hk : k = 0
  · simp [hk, absK_zero]
  · have hp : 0 < absK k ^ 2 := pow_pos (zero_lt_one.trans_le (one_le_absK hk)) 2
    refine (mul_le_mul_of_nonneg_left (csSup_le (Set.nonempty_Ici.image _) (key k hk))
      hp.le).trans_eq ?_
    rw [mul_inv_cancel_left₀ hp.ne']

end Return

/-- **Solutions for all time of an equation of epitaxial growth on the torus, in Fourier
coefficients.** The existence sentence of Theorem 1, page 8, of David M. Ambrose,
arXiv:1807.01740v1, in dimension 2 with the period `2 pi`. For every `α ∈ (0, 1)` and every complex
family `h0` on `ℤ²` with `h0 0 = 0` for which `∑ |k|² |h0_k|` converges and is at most
`(1 - α) / (2 (2 - α))`, there is a family `h_k(t)` such that every `h_k` is continuous on
`[0, ∞)` with `h_k(0) = h0_k`; for every `t > 0` and every `k`, `h_k'(t) = -|k|² E_k(t)`, where
`E_k(t)` is the `k`-th Fourier coefficient of `exp (∑ |j|² h_j(t) exp (i j.x))`; and
`∑ |k|² sup_{t ≥ 0} exp (α t |k|) |h_k(t)|` converges, with the supremum finite for every `k ≠ 0`.

The statement is about the existence of such a family on the whole half line, mode by mode at
positive times. The paper has more: every dimension, data with a mean different from zero, and the
last sentence of Theorem 1, that `h(t, ·)` is analytic with radius of analyticity at least `α t`.
The weight `exp (α t |k|)` is kept here and no sentence on analyticity is proved. The function
`h(t, x)` as an object and Section 3 (the theorem on `ℝⁿ`) are also out of scope. Uniqueness is not
claimed; Theorem 1 does not claim it either. Nothing is said about real data giving a real
solution. -/
theorem epitaxial_global_solution : ∀ α : ℝ, 0 < α → α < 1 → ∀ h0 : ℤ × ℤ → ℂ, IsData α h0 →
    ∃ h : ℤ × ℤ → ℝ → ℂ, IsSolution h0 h ∧ HasFiniteNorm α h := by
  intro α hα h1 h0 ⟨hz, hs, hb⟩
  have hu : Summable fun k => ‖data h0 k‖ := hs.congr fun k => (norm_data k).symm
  obtain ⟨x, hx⟩ := exists_fixed hα.le h1 hu (by simpa only [norm_data] using hb)
  exact ⟨sol α x, isSolution hα.le h1 hu hx hz, hasFiniteNorm x⟩

end RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

end
