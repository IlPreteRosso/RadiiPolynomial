import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Carrier
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Orthogonality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Separation of summable Legendre series by orthogonality. -/

noncomputable section

namespace RadiiPolynomial.Legendre

open MeasureTheory
open scoped Interval

namespace Internal

/-- Integrating the series against the m-th Legendre polynomial extracts its coefficient. -/
private theorem integral_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℕ → E) (ha : Summable fun n => ‖a n‖) (m : ℕ) :
    (∫ s in (-1 : ℝ)..1, evalRecurrence s m • (∑' n, evalRecurrence s n • a n)) =
      (2 / (2 * (m : ℝ) + 1) : ℝ) • a m := by
  let term (n : ℕ) (s : ℝ) : E := (evalRecurrence s n * evalRecurrence s m) • a n
  have hterm (n : ℕ) : Continuous (term n) :=
    ((evalRecurrence_continuous n).mul (evalRecurrence_continuous m)).smul continuous_const
  have hs : Summable fun n => ∫ s in (-1 : ℝ)..1, ‖term n s‖ := by
    apply (ha.mul_left 2).of_nonneg_of_le
    · intro n
      exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => norm_nonneg _)
    · intro n
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (-1 : ℝ)) (b := (1 : ℝ)) (C := ‖a n‖)
        (f := fun s => ‖term n s‖) fun s hs => by
          have hmem := Set.uIoc_subset_uIcc hs
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
          rw [norm_norm]
          simp only [term, norm_smul, norm_mul, Real.norm_eq_abs]
          have hbound (i : ℕ) := evalRecurrence_abs_le_one (abs_le.mpr hmem) i
          exact mul_le_of_le_one_left (norm_nonneg _) <|
            by simpa only [one_mul] using
              mul_le_mul (hbound n) (hbound m) (abs_nonneg _) zero_le_one
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at h
      exact (Real.le_norm_self _).trans (h.trans_eq (mul_comm _ _))
  have hsum : (∑' n, ∫ s in (-1 : ℝ)..1, term n s) =
      ∫ s in (-1 : ℝ)..1, ∑' n, term n s := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs ⊢
    exact integral_tsum_of_summable_integral_norm
      (fun n => ((hterm n).intervalIntegrable (-1) 1).1) hs
  have he (s : ℝ) : (∑' n, term n s) =
      evalRecurrence s m • (∑' n, evalRecurrence s n • a n) := by
    rw [← tsum_const_smul'']
    exact tsum_congr fun n => by
      change (evalRecurrence s n * evalRecurrence s m) • a n = _
      rw [← mul_smul, mul_comm]
  have hAtom (n : ℕ) : (∫ s in (-1 : ℝ)..1, term n s) =
      if n = m then (2 / (2 * (m : ℝ) + 1) : ℝ) • a m else 0 := by
    rw [show term n = fun s => (evalRecurrence s n * evalRecurrence s m) • a n from rfl,
      intervalIntegral.integral_smul_const, evalRecurrence_integral_mul]
    by_cases hn : n = m <;> simp [hn]
  simp_rw [he] at hsum
  rw [← hsum, tsum_eq_single m (fun n hn => by rw [hAtom n, ite_eq_right hn]), hAtom m,
    ite_eq_left rfl]

/-- Agreement at every point of the interval determines the entire coefficient sequence. -/
theorem ext_of_tsum_eq {K : Type*} {w : ℕ → ℝ}
    [NormedField K] [CompleteSpace K] [NormedSpace ℝ K] [PosWeight w] [WeightFloor w]
    {x y : Series K w}
    (h : ∀ s : ℝ, |s| ≤ 1 →
      (∑' n, evalRecurrence s n • x.coeff n) = ∑' n, evalRecurrence s n • y.coeff n) :
    x = y := by
  apply Series.ext
  intro m
  have hm := intervalIntegral.integral_congr
    (a := (-1 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (f := fun s => evalRecurrence s m • (∑' n, evalRecurrence s n • x.coeff n))
    (g := fun s => evalRecurrence s m • (∑' n, evalRecurrence s n • y.coeff n))
    (fun s hs => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      dsimp only
      rw [h s (abs_le.mpr hs)])
  rw [integral_moment _ x.summable_norm_coeff, integral_moment _ y.summable_norm_coeff] at hm
  exact (smul_right_injective K (show (2 / (2 * (m : ℝ) + 1) : ℝ) ≠ 0 by positivity)) hm

end Internal
end RadiiPolynomial.Legendre
