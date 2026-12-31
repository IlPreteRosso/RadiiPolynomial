import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Integral
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.SeriesIntegral

/-!
# Exact weighted error for the first-kind Chebyshev integral

Each coefficient occurs once. Odd modes have zero integral. For nondecreasing
weights the first omitted even mode therefore has the highest integral per
unit of weighted mass, including at cutoff zero.
-/

namespace RadiiPolynomial.ChebyshevIntegral

open Set Polynomial.Chebyshev

variable {w : ℕ → ℝ}

/-- The numerator is the first omitted even moment in absolute value.
The denominator is the weight of that same mode, which can exceed the
weight of the first omitted mode. -/
theorem weighted_error_le_iff (hw : ∀ i, 1 ≤ w i) (mono : Monotone w)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    tailConstant N / w (firstEven N) ≤ C ↔
      ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+N)| * w (n+N)) m →
        |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode a x) -
          ∑ i ∈ Finset.range N, a i * moment i| ≤ m * C := by
  have hb (i : ℕ) (x : ℝ) (hx : x ∈ uIcc (-1 : ℝ) 1) : |mode i x| ≤ 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact abs_eval_T_real_le_one _ (abs_le.mpr hx)
  have hm : moment = SeriesIntegral.moment (-1) 1 mode := funext fun i => (integral_mode i).symm
  rw [hm, ← SeriesIntegral.weighted_price_iff (φ := mode) (fun _ => Polynomial.continuous _) hb hw N hC,
    div_le_iff₀ (zero_lt_one.trans_le (hw _))]
  constructor
  · intro h i hi
    unfold SeriesIntegral.moment
    by_cases he : i % 2 = 0
    · have hle : firstEven N ≤ i := by unfold firstEven; omega
      exact (abs_integral_le N i hi).trans (h.trans (mul_le_mul_of_nonneg_left (mono hle) hC))
    rw [integral_mode, ite_eq_right he, abs_zero]
    exact mul_nonneg hC (zero_le_one.trans (hw i))
  · intro h
    rw [← abs_integral_firstEven]
    exact h (firstEven N) (Nat.le_add_right _ _)

/-- Ordinary integral error at the least uniform price per unit of weighted mass. -/
theorem weighted_error_le (hw : ∀ i, 1 ≤ w i) (mono : Monotone w)
    {N : ℕ} {a : ℕ → ℝ} {m : ℝ}
    (h : HasSum (fun n => |a (n+N)| * w (n+N)) m) :
    |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode a x) -
      ∑ i ∈ Finset.range N, a i * moment i| ≤ m * (tailConstant N / w (firstEven N)) := by
  have h0 : 0 ≤ tailConstant N := (abs_integral_firstEven N) ▸ abs_nonneg _
  exact (weighted_error_le_iff hw mono N (div_nonneg h0 (zero_le_one.trans (hw _)))).mp
    le_rfl a m h

end RadiiPolynomial.ChebyshevIntegral
