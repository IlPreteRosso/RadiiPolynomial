import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Carrier
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Orthogonality
import RadiiPolynomial.Analysis.Calculus.SeriesIntegral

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
  let φ (n : ℕ) (s : ℝ) := evalRecurrence s n * evalRecurrence s m
  have hφ (n : ℕ) (s : ℝ) (hs : s ∈ Set.uIcc (-1 : ℝ) 1) : |φ n s| ≤ 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have bound := evalRecurrence_abs_le_one (abs_le.mpr hs)
    unfold φ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bound m)).trans (bound n)
  have hsum := (SeriesIntegral.analyze_smul (φ := φ)
    (fun n => (evalRecurrence_continuous n).mul (evalRecurrence_continuous m)) hφ ha).2.2
  have he (s : ℝ) : (∑' n, φ n s • a n) =
      evalRecurrence s m • (∑' n, evalRecurrence s n • a n) := by
    rw [← tsum_const_smul'']
    exact tsum_congr fun n => by rw [← mul_smul, mul_comm]
  simp_rw [← he]
  rw [← hsum.tsum_eq]
  simp only [SeriesIntegral.moment, φ, evalRecurrence_integral_mul, ite_smul, zero_smul]
  rw [tsum_eq_single m]
  · simp
  · intro n hn
    simp [hn]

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

/-- Integration against the uniform law reads the degree-zero coefficient.
The displayed integral uses Lebesgue measure of total mass two. -/
theorem integral_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℕ → E) (ha : Summable fun n => ‖a n‖) :
    (∫ s in (-1 : ℝ)..1, ∑' n, evalRecurrence s n • a n) = (2 : ℝ) • a 0 := by
  simpa [evalRecurrence] using Internal.integral_moment a ha 0

end RadiiPolynomial.Legendre
