import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import RadiiPolynomial.Analysis.Calculus.ExponentialSeries
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Majorant

/-!
# An even solitary wave of the Kawahara equation: the double series

`expSum h z k x = ∑ h_p (-z_p)^k exp (-z_p x)` over `p` in `ℕ × ℕ`, for `x > -1`. The derivative
(`hasDerivAt_expSum`), the limit at `+∞` (`tendsto_expSum`) and the product in `expSum_equation` are
those of `Analysis/Calculus/ExponentialSeries`, with the exponents `-z_p`. `expSum_equation` turns a
recursion of the coefficients into the differential equation, order by order in values of the
series. The first part encloses a series at `x = 0` by its terms of degree at most 20.
-/

open Finset ComplexConjugate Filter Topology RadiiPolynomial
open scoped DiscreteConvolution

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-! ### Summability on `ℕ × ℕ` and the tail beyond degree 20 -/

theorem summable_poly_geom (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + p.2 + 1) ^ k * r ^ (p.1 + p.2) := by
  have h : Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n := by
    have h2 : Summable fun n : ℕ => (n : ℝ) ^ k * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_pos h0])
    refine (((summable_nat_add_iff 1).2 h2).mul_left r⁻¹).congr fun n => ?_
    push_cast
    rw [pow_succ]
    field_simp
  refine (h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le
    (fun _ => by positivity) fun p => ?_
  have h3 : ((p.1 : ℝ) + p.2 + 1) ^ k ≤ (((p.1 : ℝ) + 1) * (p.2 + 1)) ^ k := by
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) (Nat.cast_nonneg (α := ℝ) p.2)]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  rw [pow_add, mul_pow]; ring

private theorem tail_geom (d : ℕ) (h : 21 ≤ d) :
    ((d : ℝ) + 1) ^ 4 * (104 / 1000) ^ d ≤ 1 / (4 * 10 ^ 12) * (4 / 5) ^ d := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : (((d + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ (3 / 2 * ((d : ℝ) + 1)) ^ 4 := by
      gcongr
      push_cast
      have : (21 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h2 : (0 : ℝ) < (104 / 1000) ^ d := by positivity
    have h3 : (0 : ℝ) < ((d : ℝ) + 1) ^ 4 := by positivity
    rw [pow_succ (104 / 1000 : ℝ) d, pow_succ (4 / 5 : ℝ) d]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [mul_pow]
    nlinarith [mul_pos h3 h2]

private theorem hasSum_fourFifths : HasSum (fun p : ℕ × ℕ => (4 / 5 : ℝ) ^ (p.1 + p.2)) 25 := by
  have h := hasSum_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  have h2 := h.mul h (h.summable.mul_of_nonneg h.summable (fun _ => by positivity)
    (fun _ => by positivity))
  convert h2 using 1
  · funext p; rw [pow_add]
  · norm_num

/-- The bound under which a series is enclosed by its part of degree at most 20. -/
def Small (f : ℕ × ℕ → ℂ) : Prop :=
  ∀ p, ‖f p‖ ≤ 1500 * (((p.1 : ℝ) + p.2 + 1) ^ 4 * (104 / 1000) ^ (p.1 + p.2))

theorem Small.summable {f : ℕ × ℕ → ℂ} (hf : Small f) : Summable f :=
  .of_norm_bounded ((summable_poly_geom 4 (by norm_num) (by norm_num)).mul_left 1500) hf

/-- A small series lies in the ball computed from its terms of degree at most 20. -/
theorem headB_mem {f : ℕ × ℕ → ℂ} {F : ℕ → ℕ → ComplexBall} (hf : Small f)
    (hF : ∀ m n, m + n ≤ truncationDegree → Mem (f (m, n)) (F m n)) :
    Mem (∑' p, f p) (headB F) := by
  set g : ℕ × ℕ → ℂ := fun p => if p.1 + p.2 ≤ truncationDegree then f p else 0
  have hg0 : ∀ p ∉ range (truncationDegree + 1) ×ˢ range (truncationDegree + 1), g p = 0 := by
    intro p hp
    simp only [mem_product, mem_range] at hp
    exact ite_eq_right (by omega)
  have hg : HasSum g (∑ p ∈ range (truncationDegree + 1) ×ˢ range (truncationDegree + 1), g p) :=
    hasSum_sum_of_ne_finset_zero hg0
  refine Mem.widen (z := ∑ m ∈ range (truncationDegree + 1), ∑ n ∈ range (truncationDegree + 1),
    g (m, n)) ?_ ?_
  · refine mem_sum fun m _ => mem_sum fun n _ => ?_
    by_cases h : m + n ≤ truncationDegree
    · simpa [g, h] using hF m n h
    · simpa [g, h] using mem_zero
  · rw [← sum_product (f := g), ← hg.tsum_eq, ← hf.summable.tsum_sub hg.summable]
    refine (tsum_of_norm_bounded (hasSum_fourFifths.mul_left (1500 * (1 / (4 * 10 ^ 12))))
      fun p => ?_).trans
      (by norm_num [tailE])
    by_cases h : p.1 + p.2 ≤ truncationDegree
    · simp only [g, h, ite_true, sub_self, norm_zero]; positivity
    · simp only [g, h, ite_false, sub_zero]
      refine (hf p).trans ?_
      have := tail_geom (p.1 + p.2) (by unfold truncationDegree at h; omega)
      push_cast at this
      rw [mul_assoc]
      gcongr

/-! ### The chain of derivatives -/

/-- One term of the series: `h_p (-z_p)^k exp(-z_p x)`. -/
noncomputable def expTerm (h z : ℕ × ℕ → ℂ) (k : ℕ) (p : ℕ × ℕ) (x : ℝ) : ℂ :=
  h p * (-z p) ^ k * Complex.exp (-z p * x)

/-- The series of order `k`: `∑ h_p (-z_p)^k exp(-z_p x)`. -/
noncomputable def expSum (h z : ℕ × ℕ → ℂ) (k : ℕ) (x : ℝ) : ℂ := ∑' p, expTerm h z k p x

/-- Coefficients `h` and exponents `z` with `0 ≤ Re z` and absolute convergence of the series of
every order at `x = -1`. -/
structure Admissible (h z : ℕ × ℕ → ℂ) : Prop where
  /-- The exponents have nonnegative real part. -/
  re : ∀ p, 0 ≤ (z p).re
  /-- The weighted absolute sum of every order at `x = -1` is finite. -/
  sum : ∀ k : ℕ, Summable fun p => ‖h p‖ * ‖z p‖ ^ k * Real.exp (z p).re

variable {h z : ℕ × ℕ → ℂ}

/-- The sums at every `b ≥ -1`, for the exponents `-z p`. -/
theorem Admissible.sum_at (hG : Admissible h z) (k : ℕ) {b : ℝ} (hb : -1 ≤ b) :
    Summable fun p => ‖h p‖ * ‖-z p‖ ^ k * Real.exp ((-z p).re * b) :=
  summable_norm_mul_exp_of_le (fun p => .inr (by simpa using hG.re p)) hb
    ((hG.sum k).congr fun p => by simp)

/-- For admissible `h`, `z` the series of order `k` has at every `x > -1` the derivative given by
the series of order `k + 1`. -/
theorem hasDerivAt_expSum (hG : Admissible h z) (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (expSum h z k) (expSum h z (k + 1) x) x :=
  hasDerivAt_tsum_exp_of_re_nonpos (fun p => .inr (by simpa using hG.re p)) hx
    (hG.sum_at k le_rfl) (hG.sum_at (k + 1) le_rfl)

/-- If `h`, `z` are admissible and the exponents of the nonzero coefficients have positive real
part, the series of every order tends to 0 at `+∞`. -/
theorem tendsto_expSum (hG : Admissible h z) (hpos : ∀ p, h p = 0 ∨ 0 < (z p).re) (k : ℕ) :
    Tendsto (expSum h z k) atTop (𝓝 0) :=
  (tendsto_tsum_exp_atTop (fun p => (hpos p).imp (fun h => by rw [h, zero_mul]) fun h => by
    simpa using h) (hG.sum_at k le_rfl)).2

/-- The series of order `k` at `x = 0`. -/
theorem expSum_zero (k : ℕ) : expSum h z k 0 = (-1) ^ k * ∑' p, h p * z p ^ k := by
  rw [expSum, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [expTerm, neg_pow (z p), Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-! ### Products -/

/-- The fibre of an element of `ℕ × ℕ` under addition. The instance is scoped to this example. -/
scoped instance instHasAntidiagonalProd : HasAntidiagonal (ℕ × ℕ) where
  antidiagonal k :=
    (antidiagonal k.1 ×ˢ antidiagonal k.2).map (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ).toEmbedding
  mem_antidiagonal {n a} := by
    obtain ⟨⟨a, b⟩, c, d⟩ := a
    obtain ⟨m, n⟩ := n
    simp [Equiv.prodProdProdComm]

theorem sum_anti (F : (ℕ × ℕ) × ℕ × ℕ → ℂ) (m n : ℕ) :
    ∑ q ∈ antidiagonal (m, n), F q
      = ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1), F ((i, j), (m - i, n - j)) := by
  show ∑ q ∈ (antidiagonal m ×ˢ antidiagonal n).map _, F q = _
  rw [sum_map, sum_product, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- **From the recursion to the equation.** Let `h`, `z` and `g`, `y` be admissible. If
`z_(p+q) = y_p + z_q` and
`symbol nu (z_p) h_p = - k ∑_(q+r=p) g_q h_r`, then `H = expSum h z 0` satisfies on `x > -1`
`(1 - nu) H - l1 H'' + l2 H'''' + k (expSum g y 0) H = 0`. Here `H''` and `H''''` are the series of
orders 2 and 4, the derivatives of `H` by `hasDerivAt_expSum`. -/
theorem expSum_equation {g y : ℕ × ℕ → ℂ} (hG : Admissible h z) (hG' : Admissible g y)
    {nu : ℝ} {k : ℂ} (hz : ∀ p q, z (p + q) = y p + z q)
    (hrec : ∀ p, symbol nu (z p) * h p = -k * ∑ q ∈ antidiagonal p, g q.1 * h q.2)
    {x : ℝ} (hx : -1 < x) :
    (1 - nu) * expSum h z 0 x - l1 * expSum h z 2 x + l2 * expSum h z 4 x
      + k * (expSum g y 0 x * expSum h z 0 x) = 0 := by
  have n : ∀ {f u : ℕ × ℕ → ℂ}, Admissible f u → ∀ j, Summable fun p => ‖expTerm f u j p x‖ :=
    fun hf j => (hf.sum_at j hx.le).congr fun p => by
      rw [expTerm, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.re_mul_ofReal]
  have s : ∀ j, HasSum (fun p => expTerm h z j p x) (expSum h z j x) :=
    fun j => (n hG j).of_norm.hasSum
  have m : HasSum (fun p => (g ⋆ᵣ₊ h) p * Complex.exp (-z p * x))
      (expSum g y 0 x * expSum h z 0 x) := by
    simpa [expSum, expTerm] using hasSum_addRingConvolution_mul_exp (g := g) (y := fun p => -y p)
      (h := h) (z := fun p => -z p) (x := x) (fun p q => by rw [hz]; ring)
      (by simpa [expTerm] using n hG' 0) (by simpa [expTerm] using n hG 0)
  refine ((((s 0).mul_left (1 - nu : ℂ)).sub ((s 2).mul_left (l1 : ℂ))).add ((s 4).mul_left
    (l2 : ℂ))).add (m.mul_left k) |>.unique (hasSum_zero.congr_fun fun p => ?_)
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]
  have e := hrec p
  simp only [expTerm, symbol] at e ⊢
  linear_combination Complex.exp (-z p * x) * e

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
