import RadiiPolynomial.Algebra.Polynomial.Legendre.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-shift bounds for a three-term recurrence

The convex mixing argument retains the negative term of the recurrence.
For Legendre polynomials it bounds each column in the weighted Laurent norm
without constructing its individual connection coefficients. Compare
DLMF 18.5.11 at λ = 1/2 for the classical explicit cosine expansion.
-/

namespace RadiiPolynomial.Legendre

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

variable {ν : ℝ}

private theorem mix_bound (p u v : A) (hp : ‖p‖ ≤ ν)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ‖p * (a • u + (1 - a) • v)‖ ≤ ν * (a * ‖u‖ + (1 - a) * ‖v‖) := by
  refine (norm_mul_le _ _).trans ?_
  refine mul_le_mul hp ((norm_add_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg p).trans hp)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.mpr hb)]

/-- A pair of mutually inverse shifts realizes this three-term recurrence
as two shifts after a convex averaging step. Their norm bound `ν` gives
`‖f k‖ ≤ ν ^ k` with the unit bound needed at degree zero. -/
theorem norm_three_term (hunit : ‖(1 : A)‖ ≤ 1) (p q : A) (hp : ‖p‖ ≤ ν) (hq : ‖q‖ ≤ ν)
    (hpq : p * q = 1) (hqp : q * p = 1)
    (f : ℕ → A) (h₀ : f 0 = 1) (h₁ : f 1 = (2 : ℝ)⁻¹ • (p + q))
    (step : ∀ n : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        f (n + 2) = a • ((p + q) * f (n + 1)) - (2 * a - 1) • f n)
    (k : ℕ) : ‖f k‖ ≤ ν ^ k := by
  have H (n : ℕ) : ∃ u v : A, f (n + 1) = u + v ∧ f n = q * u + p * v ∧
      ‖u‖ + ‖v‖ ≤ ν ^ (n + 1) := by
    induction n with
    | zero =>
      refine ⟨(2 : ℝ)⁻¹ • p, (2 : ℝ)⁻¹ • q, ?_, ?_, ?_⟩
      · rw [h₁, smul_add]
      · rw [h₀, mul_smul_comm, mul_smul_comm, hqp, hpq]
        module
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
        rw [pow_one]
        linarith
    | succ n ih =>
      obtain ⟨u, v, h, h', hu⟩ := ih
      obtain ⟨a, ha, hb, hstep⟩ := step n
      refine ⟨p * (a • u + (1 - a) • v), q * (a • v + (1 - a) • u), ?_, ?_, ?_⟩
      · rw [hstep, h, h']
        simp only [add_mul, mul_add, mul_smul_comm]
        module
      · rw [h, ← mul_assoc, ← mul_assoc, hqp, hpq, one_mul, one_mul]
        module
      · rw [pow_succ' ν (n + 1)]
        linarith only [mix_bound p u v hp a ha hb, mix_bound q v u hq a ha hb,
          mul_le_mul_of_nonneg_left hu ((norm_nonneg p).trans hp)]
  cases k with
  | zero =>
    rw [h₀, pow_zero]
    exact hunit
  | succ n =>
    obtain ⟨u, v, h, _, hu⟩ := H n
    rw [h]
    exact (norm_add_le _ _).trans hu

/-- Legendre polynomials evaluated at the half-sum of two inverse shifts
of norm at most `ν` have norm at most `ν ^ k`. -/
theorem norm_evalRecurrence_half_add_le [Module ℚ A] (hunit : ‖(1 : A)‖ ≤ 1) (p q : A) (hp : ‖p‖ ≤ ν)
    (hq : ‖q‖ ≤ ν) (hpq : p * q = 1) (hqp : q * p = 1) (k : ℕ) :
    ‖evalRecurrence ((2 : ℝ)⁻¹ • (p + q)) k‖ ≤ ν ^ k := by
  apply norm_three_term hunit p q hp hq hpq hqp _ rfl rfl _ k
  intro n
  refine ⟨(2 * ((n : ℝ) + 1) + 1) / (2 * (n + 2)), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · rw [evalRecurrence]
    simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, smul_mul_assoc, smul_sub, smul_smul]
    congr 2 <;> field_simp
    ring

end RadiiPolynomial.Legendre
