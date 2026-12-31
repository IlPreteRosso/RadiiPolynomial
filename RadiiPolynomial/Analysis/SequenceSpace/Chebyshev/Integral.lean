import RadiiPolynomial.Analysis.Calculus.SeriesIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Ordinary integrals of Chebyshev series

Here `a n` multiplies `T n` once, including at zero. The integral is with respect
to `dx` on `[-1, 1]`. The weights of the individual modes are those of
Trefethen, *Is Gauss Quadrature Better Than Clenshaw–Curtis?*, §2,
in the formula for the Clenshaw–Curtis weights. The input here is already a
coefficient series. The only information required about the omitted part is
its absolute mass.

The IVP application and the full-interval observation share the real primitive
(14.3) under its original names. `ComplexEvaluation.lean` already constructs
`chebPrimitivePoly`, normalized at `-1`, and `integral_chebTComplex` integrates
into `ℂ`. Here the real FTC gives the endpoint difference directly in `ℝ`.
-/

noncomputable section
open Polynomial.Chebyshev

namespace ChebyshevIVP

/-- `A_k(t) := T_{k+2}(t) / (2(k+2)) - T_k(t) / (2k)`, an antiderivative of `T_{k+1}` — book
(14.3) in ℕ-shifted form. Lean's `x / 0 = 0` removes the `T_0 / 0` term at `k = 0`, so the
formula is uniform in `k`. -/
def chebAntideriv (k : ℕ) (t : ℝ) : ℝ :=
  (T ℝ ((k + 2 : ℕ) : ℤ)).eval t / (2 * ((k + 2 : ℕ) : ℝ)) -
    (T ℝ (k : ℤ)).eval t / (2 * (k : ℝ))

/-- `A_k' = T_{k+1}`, from `T_n' = n U_{n-1}` and `2 T_{n+2} = U_{n+2} - U_n`. -/
theorem hasDerivAt_chebAntideriv (k : ℕ) (t : ℝ) :
    HasDerivAt (chebAntideriv k) ((T ℝ ((k + 1 : ℕ) : ℤ)).eval t) t := by
  have h1 := ((T ℝ ((k + 2 : ℕ) : ℤ)).hasDerivAt t).div_const (2 * ((k + 2 : ℕ) : ℝ))
  have h2 := ((T ℝ (k : ℤ)).hasDerivAt t).div_const (2 * (k : ℝ))
  rw [T_derivative_eq_U] at h1 h2
  refine (h1.sub h2).congr_deriv ?_
  have h3 := congrArg (Polynomial.eval t) (two_mul_T_eq_U_sub_U ℝ ((k : ℤ) - 1))
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub, Int.cast_natCast,
    Polynomial.eval_natCast] at h3 ⊢
  rw [show (k : ℤ) - 1 + 2 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h3
  rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
  cases k with
  | zero => simp [U_neg_one] at h3 ⊢; linarith
  | succ k =>
    push_cast at h3 ⊢
    field_simp
    linear_combination -h3

/-- `∫_{-1}^t T_{k+1} = A_k(t) - A_k(-1)`. -/
theorem integral_T_succ (k : ℕ) (t : ℝ) :
    ∫ s in (-1 : ℝ)..t, (T ℝ ((k + 1 : ℕ) : ℤ)).eval s
      = chebAntideriv k t - chebAntideriv k (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_chebAntideriv k s)
    ((Polynomial.continuous _).intervalIntegrable _ _)

end ChebyshevIVP

namespace RadiiPolynomial.ChebyshevIntegral
open MeasureTheory Set ChebyshevIVP

/-- First-kind Chebyshev mode in the undoubled convention. -/
def mode (n : ℕ) (x : ℝ) := (T ℝ (n : ℤ)).eval x

/-- Ordinary integral of one first-kind mode. In particular, odd modes integrate to zero. -/
theorem integral_mode (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, mode n x) =
      if n % 2 = 0 then 2 / (1 - (n : ℝ)^2) else 0 := by
  cases n with
  | zero => norm_num [mode]
  | succ k =>
    unfold mode
    rw [integral_T_succ]
    simp only [chebAntideriv, T_eval_one, T_eval_neg_one, Int.cast_negOnePow_natCast]
    rw [pow_add]
    split
    · rw [(show Odd k by rw [Nat.odd_iff]; omega).neg_one_pow]
      obtain _ | k := k
      · omega
      push_cast
      have : (1 : ℝ) - (↑k + 1 + 1)^2 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
      ring
    · rw [(show Even k by rw [Nat.even_iff]; omega).neg_one_pow]
      ring

/-- First even index at or beyond the cutoff. -/
def firstEven (N : ℕ) := N + N % 2

/-- Sharp ordinary integral bound for individual omitted modes. -/
def tailConstant (N : ℕ) : ℝ :=
  if N = 0 then 2 else 2 / ((firstEven N : ℝ)^2 - 1)

private theorem abs_integral_even_pos (j : ℕ) (hj : j % 2 = 0) (h : 0 < j) :
    |∫ x in (-1 : ℝ)..1, mode j x| = 2 / ((j : ℝ)^2 - 1) := by
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  rw [integral_mode, ite_eq_left hj, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_neg (by nlinarith : 1 - (j : ℝ)^2 < 0), neg_sub]

/-- The first omitted even mode attains the bound, including when the cutoff is zero. -/
theorem abs_integral_firstEven (N : ℕ) :
    |∫ x in (-1 : ℝ)..1, mode (firstEven N) x| = tailConstant N := by
  by_cases h : N = 0
  · norm_num [h, firstEven, integral_mode, tailConstant]
  rw [tailConstant, ite_eq_right h, abs_integral_even_pos]
  all_goals unfold firstEven; omega

private theorem tailConstant_nonneg (N : ℕ) : 0 ≤ tailConstant N := by
  rw [← abs_integral_firstEven]
  exact abs_nonneg _

/-- Every omitted mode costs at most the first omitted even mode. -/
theorem abs_integral_le (N j : ℕ) (h : N ≤ j) :
    |∫ x in (-1 : ℝ)..1, mode j x| ≤ tailConstant N := by
  by_cases hj : j % 2 = 0
  · by_cases hj0 : j = 0
    · have h0 : N = 0 := by omega
      norm_num [hj0, h0, integral_mode, tailConstant]
    rw [abs_integral_even_pos j hj (by omega), tailConstant]
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    split
    · rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    · have hm : (2 : ℝ) ≤ firstEven N := by
        exact_mod_cast (show 2 ≤ firstEven N by unfold firstEven; omega)
      have hmj : (firstEven N : ℝ) ≤ j := by
        exact_mod_cast (show firstEven N ≤ j by unfold firstEven; omega)
      exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  · rw [integral_mode, ite_eq_right hj, abs_zero]
    exact tailConstant_nonneg N

variable {a : ℕ → ℝ} {N : ℕ} {m : ℝ}

private theorem bounded (i : ℕ) (x : ℝ) (hx : x ∈ uIcc (-1 : ℝ) 1) : |mode i x| ≤ 1 := by
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  exact abs_eval_T_real_le_one _ (abs_le.mpr hx)

/-- The same absolute tail that controls the error gives convergence and integrability. -/
theorem converges_and_integrable (h : HasSum (fun n => |a (n+N)|) m) :
    (∀ x ∈ Icc (-1 : ℝ) 1, Summable (fun n => a n * mode n x)) ∧
    IntervalIntegrable (SeriesIntegral.read mode a) volume (-1) 1 := by
  have s := SeriesIntegral.analyze (fun n => Polynomial.continuous _) bounded
    (a := a) ((summable_nat_add_iff N).mp h.summable)
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at s
  exact ⟨s.1, s.2.1⟩

/-- The signed weight of a coefficient in the ordinary integral. -/
def moment (i : ℕ) : ℝ := if i % 2 = 0 then 2 / (1 - (i : ℝ)^2) else 0

/-- A constant works uniformly for every signed remainder exactly when it is at least
`tailConstant N`. No cancellation is assumed between unknown coefficients. -/
theorem error_le_iff (N : ℕ) (C : ℝ) :
    tailConstant N ≤ C ↔
    ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+N)|) m →
      |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode a x) -
       ∑ i ∈ Finset.range N, a i * moment i| ≤ m * C := by
  have hw : moment = SeriesIntegral.moment (-1) 1 mode := funext fun i => (integral_mode i).symm
  rw [hw, ← SeriesIntegral.price_iff (φ := mode) (fun _ => Polynomial.continuous _) bounded N C]
  constructor
  · exact fun h i hi => (abs_integral_le N i hi).trans h
  · intro h
    exact (abs_integral_firstEven N).ge.trans (h (firstEven N) (Nat.le_add_right _ _))

/-- The integral differs from the signed finite sum by at most the omitted mass
times the exact worst-case cost of one omitted mode. -/
theorem error_le (h : HasSum (fun n => |a (n+N)|) m) :
    |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode a x) -
        ∑ i ∈ Finset.range N, a i * moment i| ≤ m * tailConstant N :=
  (error_le_iff N _).mp le_rfl a m h

end RadiiPolynomial.ChebyshevIntegral
