import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import RadiiPolynomial.Analysis.Norm.ConvolutionBound

/-!
# Series of exponentials `∑ h_p exp (z_p x)` with complex exponents

For coefficients `h p` and exponents `z p` in `ℂ` over an index type, let
`H x = ∑' p, h p * exp (z p * x)` for real `x`. The sign convention is `exp (z p * x)`, with a plus
sign: a mode decays at `+∞` when `(z p).re < 0`. The series of order `k` has the terms
`h p * z p ^ k * exp (z p * x)`, and its weighted absolute sum at a point `a` is
`∑ ‖h p‖ * ‖z p‖ ^ k * exp ((z p).re * a)`. This file passes from the coefficients to the function.

**The derivative, for an arbitrary index and any signs of `(z p).re`.** `hasDerivAt_tsum_exp`: the
series of order `k` has at `x` the derivative given by the series of order `k + 1`, from convergence
of order `k` at `x` and the weighted sums of order `k + 1` at one point on each side of `x`. One
order is treated at a time.

**The half line, for `(z p).re ≤ 0` on the active terms.** `summable_norm_mul_exp_of_le` moves a
weighted sum from `a` to every `b ≥ a`, and `hasDerivAt_tsum_exp_of_re_nonpos` gives the derivative
at every `x > a` from the sums at the one point `a`. Nothing is said about a derivative at `a`.

**The limit, for `(z p).re < 0` on the active terms.** `tendsto_tsum_exp_atTop` gives convergence of
the series on `[a, ∞)` and the limit `0` at `+∞`. It gives no rate: the numbers `(z p).re` may
accumulate at `0`.

**The product, for an additive index.** Under the law `z (p + q) = y p + z q` the series with
coefficients `g ⋆ᵣ₊ h` is the product of the series of `g`, `y` and of `h`, `z`
(`hasSum_addRingConvolution_mul_exp`). The convolution is Mathlib's over the fibers of the addition,
so indices such as `ℤ` and `ℕ × ℤ` are allowed.

Every statement asks for the sums that give its series a meaning. In Lean the sum of a divergent
series is `0`, and without those sums a statement about `H` could hold for that reason only.
-/

open Filter Topology
open scoped DiscreteConvolution

namespace RadiiPolynomial

/-! ### The derivative -/

private theorem norm_mul_pow_mul_exp (h z : ℂ) (k : ℕ) (x : ℝ) :
    ‖h * z ^ k * Complex.exp (z * x)‖ = ‖h‖ * ‖z‖ ^ k * Real.exp (z.re * x) := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.re_mul_ofReal]

private theorem exp_mul_le_add (r : ℝ) {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    Real.exp (r * y) ≤ Real.exp (r * a) + Real.exp (r * b) := by
  rcases le_total 0 r with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb h)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ha h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- **Termwise derivative of a series of exponentials, from two points.** Let `a < x < b`. If the
series of order `k` converges at `x`, and the weighted absolute sums of order `k + 1` are finite at
`a` and at `b`, then the series of order `k` has at `x` the derivative given by the series of order
`k + 1`. The index is any type and the real parts `(z p).re` have any sign. On an open set of real
numbers take `a` and `b` in the set, near `x`.

The two sums stand in place of a majorant near `x`, since `exp (r y) ≤ exp (r a) + exp (r b)` for
`a ≤ y ≤ b`. The argument is that of Mathlib's `hasDerivAt_tsum_of_isPreconnected`. The premise of
order `k` cannot be derived from those of order `k + 1`: the exponents may accumulate at `0`. -/
theorem hasDerivAt_tsum_exp {ι : Type*} {h z : ι → ℂ} {k : ℕ} {a b x : ℝ} (ha : a < x) (hb : x < b)
    (hx : Summable fun p => h p * z p ^ k * Complex.exp (z p * x))
    (h1 : Summable fun p => ‖h p‖ * ‖z p‖ ^ (k + 1) * Real.exp ((z p).re * a))
    (h2 : Summable fun p => ‖h p‖ * ‖z p‖ ^ (k + 1) * Real.exp ((z p).re * b)) :
    HasDerivAt (fun y : ℝ => ∑' p, h p * z p ^ k * Complex.exp (z p * y))
      (∑' p, h p * z p ^ (k + 1) * Complex.exp (z p * x)) x := by
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo a b) (y₀ := x)
    (g := fun p (y : ℝ) => h p * z p ^ k * Complex.exp (z p * y))
    (g' := fun p (y : ℝ) => h p * z p ^ (k + 1) * Complex.exp (z p * y)) (h1.add h2) isOpen_Ioo
    isPreconnected_Ioo (fun p y _ => ?_) (fun p y hy => ?_) ⟨ha, hb⟩ hx ⟨ha, hb⟩
  · refine (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (z p)).cexp.const_mul
      (h p * z p ^ k)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  · rw [norm_mul_pow_mul_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_add _ hy.1.le hy.2.le) (by positivity)

/-- **A weighted sum moves to the right.** If `(z p).re ≤ 0` wherever `h p ≠ 0`, a finite weighted
absolute sum of order `k` at `a` is finite at every `b ≥ a`. Modes with `(z p).re = 0` are allowed.
The argument is the monotonicity of `exp`. -/
theorem summable_norm_mul_exp_of_le {ι : Type*} {h z : ι → ℂ} {k : ℕ} {a b : ℝ}
    (hre : ∀ p, h p = 0 ∨ (z p).re ≤ 0) (hab : a ≤ b)
    (ha : Summable fun p => ‖h p‖ * ‖z p‖ ^ k * Real.exp ((z p).re * a)) :
    Summable fun p => ‖h p‖ * ‖z p‖ ^ k * Real.exp ((z p).re * b) := by
  refine ha.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
  rcases hre p with hp | hp
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hab hp))
      (by positivity)

/-- **Termwise derivative on a half line.** If `(z p).re ≤ 0` wherever `h p ≠ 0`, and the weighted
absolute sums of orders `k` and `k + 1` are finite at the one point `a`, then at every `x > a` the
series of order `k` has the derivative given by the series of order `k + 1`. Oscillating modes,
`(z p).re = 0`, are allowed. Nothing is said at `a`, where the two-sided derivative can fail to
exist.

This is `hasDerivAt_tsum_exp` with the sums moved to the right by `summable_norm_mul_exp_of_le`. -/
theorem hasDerivAt_tsum_exp_of_re_nonpos {ι : Type*} {h z : ι → ℂ} {k : ℕ} {a x : ℝ}
    (hre : ∀ p, h p = 0 ∨ (z p).re ≤ 0) (hx : a < x)
    (h0 : Summable fun p => ‖h p‖ * ‖z p‖ ^ k * Real.exp ((z p).re * a))
    (h1 : Summable fun p => ‖h p‖ * ‖z p‖ ^ (k + 1) * Real.exp ((z p).re * a)) :
    HasDerivAt (fun y : ℝ => ∑' p, h p * z p ^ k * Complex.exp (z p * y))
      (∑' p, h p * z p ^ (k + 1) * Complex.exp (z p * x)) x :=
  hasDerivAt_tsum_exp hx (lt_add_one x)
    (.of_norm ((summable_norm_mul_exp_of_le hre hx.le h0).congr fun _ =>
      (norm_mul_pow_mul_exp _ _ _ _).symm)) h1
    (summable_norm_mul_exp_of_le hre (hx.trans (lt_add_one x)).le h1)

/-! ### The limit at `+∞` -/

/-- **Decay of a series of exponentials.** If every term of order `k` has a zero coefficient
`h p * z p ^ k` or `(z p).re < 0`, and the weighted absolute sum of order `k` is finite at one point
`a`, then the series of order `k` converges at every `x ≥ a`, and its sum tends to `0` at `+∞`. For
`k ≥ 1` a constant mode `z p = 0` is allowed.

There is no rate, since the numbers `(z p).re` may accumulate at `0`. A mode with `(z p).re = 0` and
a nonzero coefficient is excluded: `exp (I x)` has no limit. The argument is Mathlib's
`tendsto_tsum_of_dominated_convergence`, with the terms at `a` as majorant. -/
theorem tendsto_tsum_exp_atTop {ι : Type*} {h z : ι → ℂ} {k : ℕ} {a : ℝ}
    (hre : ∀ p, h p * z p ^ k = 0 ∨ (z p).re < 0)
    (ha : Summable fun p => ‖h p‖ * ‖z p‖ ^ k * Real.exp ((z p).re * a)) :
    (∀ x : ℝ, a ≤ x → Summable fun p => h p * z p ^ k * Complex.exp (z p * x)) ∧
      Tendsto (fun x : ℝ => ∑' p, h p * z p ^ k * Complex.exp (z p * x)) atTop (𝓝 0) := by
  have hb : ∀ x : ℝ, a ≤ x → ∀ p, ‖h p * z p ^ k * Complex.exp (z p * x)‖
      ≤ ‖h p‖ * ‖z p‖ ^ k * Real.exp ((z p).re * a) := fun x hx p => by
    rcases hre p with hp | hp
    · rw [hp, zero_mul, norm_zero]; positivity
    · rw [norm_mul_pow_mul_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hx hp.le))
        (by positivity)
  refine ⟨fun x hx => .of_norm_bounded ha (hb x hx), ?_⟩
  have ht : ∀ p, Tendsto (fun x : ℝ => h p * z p ^ k * Complex.exp (z p * x)) atTop (𝓝 0) := by
    intro p
    rcases hre p with hp | hp
    · simp [hp]
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_mul_pow_mul_exp, mul_zero, Function.comp_def, id_eq] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hp)).const_mul
          (‖h p‖ * ‖z p‖ ^ k)
  simpa using tendsto_tsum_of_dominated_convergence ha ht ((eventually_ge_atTop a).mono hb)

/-! ### The product -/

/-- **The product of two series of exponentials under a shifted law.** On an additive monoid let
`z (p + q) = y p + z q`. If the series of `g`, `y` and of `h`, `z` converge absolutely at the point
`x`, then the series with coefficients `g ⋆ᵣ₊ h` and exponents `z` converges at `x`, and its sum is
the product of the two sums. The index need not be commutative and its fibers may be infinite.

The law says that `y` is additive and `z p = y p + z 0`, so the series of `h`, `z` is multiplied by
the series of `g`, `y` and need not belong to the same algebra. At a fixed output the exponential is
constant on the fiber; the sum is then `DiscreteConvolution.hasSum_addRingConvolution`. On an index
with finite fibers a recursion of the coefficients is often given with a finite sum; rewrite it by
Mathlib's `DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal`. -/
theorem hasSum_addRingConvolution_mul_exp {A : Type*} [AddMonoid A] {g y h z : A → ℂ} {x : ℝ}
    (hz : ∀ p q, z (p + q) = y p + z q) (hg : Summable fun p => ‖g p * Complex.exp (y p * x)‖)
    (hh : Summable fun p => ‖h p * Complex.exp (z p * x)‖) :
    HasSum (fun p => (g ⋆ᵣ₊ h) p * Complex.exp (z p * x))
      ((∑' p, g p * Complex.exp (y p * x)) * ∑' p, h p * Complex.exp (z p * x)) := by
  refine (DiscreteConvolution.hasSum_addRingConvolution hg hh).congr_fun fun p => ?_
  rw [DiscreteConvolution.addRingConvolution_apply, DiscreteConvolution.addRingConvolution_apply,
    ← tsum_mul_right]
  refine tsum_congr fun q => ?_
  have e : z p = y q.1.1 + z q.1.2 := by rw [← hz, DiscreteConvolution.mem_addFiber.1 q.2]
  rw [e, add_mul, Complex.exp_add]
  ring

end RadiiPolynomial
