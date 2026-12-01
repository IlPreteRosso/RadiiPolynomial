import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula
import Mathlib.Analysis.Real.Sqrt

/-! The exact algebraic rounding enclosure for the delay coefficient. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma

noncomputable def roundedSqrt3 : ℝ := (sqrt3Num : ℝ)/(scaleNat:ℝ)

theorem roundedSqrt3_error :
    0 ≤ Real.sqrt 3 - roundedSqrt3 ∧ Real.sqrt 3 - roundedSqrt3 ≤ 1/(scaleNat:ℝ) := by
  have hp : (0:ℝ) < (scaleNat:ℝ) := by norm_num [scaleNat]
  have hl : (sqrt3Num:ℝ)^2 ≤ 3*(scaleNat:ℝ)^2 := by exact_mod_cast sqrt3_bracket.1
  have hu : 3*(scaleNat:ℝ)^2 ≤ ((sqrt3Num:ℝ)+1)^2 := by
    exact_mod_cast sqrt3_bracket.2.le
  have ht : roundedSqrt3 ≤ Real.sqrt 3 := by
    apply Real.le_sqrt_of_sq_le
    unfold roundedSqrt3
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hl
  have h : Real.sqrt 3 ≤ ((sqrt3Num:ℝ)+1)/(scaleNat:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hu
  rw [add_div] at h
  exact ⟨sub_nonneg.mpr ht, sub_le_iff_le_add.mpr (by simpa [roundedSqrt3,add_comm] using h)⟩

end RadiiPolynomial.Examples.Marchal.Internal.Residual
