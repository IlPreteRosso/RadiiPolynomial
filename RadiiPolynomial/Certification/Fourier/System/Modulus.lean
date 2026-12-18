import RadiiPolynomial.Certification.Fourier.Head

/-!
# A rational upper bound of the modulus of a Gaussian rational

For a pair `z = (a, b)` of rationals put `M = max |a| |b|` and `m = min |a| |b|`. Then
`cabsU z = M + (5/12) m` is an upper bound of `‖a + b i‖ = √(M² + m²)`: since `M ≥ m ≥ 0`,
`(M + 5m/12)² − M² − m² = m (120 M − 119 m) / 144 ≥ 0`. It is exact on real and on purely
imaginary data (`m = 0`), loses at most a factor `13/12` (at `m/M = 5/12`; at `|a| = |b|` the
factor is `(17/12)/√2 < 1.002`); the majorant `reim z = |a| + |b|` of
`Certification/Fourier/Head.lean` loses up to `√2`. `cabsU` is an upper bound, not the modulus
in general.
-/

namespace RadiiPolynomial.Certification.Fourier

/-- **The rational upper bound** `max |a| |b| + (5/12) min |a| |b|` of the modulus of
`a + b i` (UPPER; exact when `a = 0` or `b = 0`). -/
def cabsU (z : ℚ × ℚ) : ℚ :=
  max (qabs z.1) (qabs z.2) + 5 / 12 * min (qabs z.1) (qabs z.2)

/-- The upper bound is nonnegative. -/
theorem cabsU_nonneg (z : ℚ × ℚ) : 0 ≤ cabsU z := by
  rw [cabsU, qabs_eq, qabs_eq]
  positivity

/-- **Soundness of the upper bound**: `‖a + b i‖ ≤ max |a| |b| + (5/12) min |a| |b|`. -/
theorem norm_le_cabsU (z : ℚ × ℚ) : ‖toC z‖ ≤ (cabsU z : ℝ) := by
  refine (sq_le_sq₀ (norm_nonneg _) (Rat.cast_nonneg.2 (cabsU_nonneg z))).1 ?_
  rw [sq_norm_toC, ← Rat.cast_pow, Rat.cast_le, cnormSq, cabsU, qabs_eq, qabs_eq,
    ← abs_mul_abs_self z.1, ← abs_mul_abs_self z.2]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, min_eq_left h]
    nlinarith [abs_nonneg z.1, mul_nonneg (abs_nonneg z.1) (sub_nonneg.2 h)]
  · rw [max_eq_left h, min_eq_right h]
    nlinarith [abs_nonneg z.2, mul_nonneg (abs_nonneg z.2) (sub_nonneg.2 h)]

end RadiiPolynomial.Certification.Fourier
