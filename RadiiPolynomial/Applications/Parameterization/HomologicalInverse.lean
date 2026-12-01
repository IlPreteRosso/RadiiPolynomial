import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Scalar
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal

/-!
# The diagonal inverse on a Fourier–Taylor layer

At a fixed Taylor index, write the constant part of the homological symbol as
a complex shift `ζ`. On Fourier mode `k`, the symbol is `i ω k + ζ`. For real
`ω` and `ζ.re ≠ 0`, division by this symbol defines a bounded operator on the
weighted ℓ¹ carrier for any positive Fourier weight, with norm at most
`1 / |ζ.re|`. `Layer` names the bilateral geometric carrier used by the
two example specializations.

The coefficient recovery theorem allows the original homological multiplier
to be used row by row without assuming it is a bounded operator on this carrier.
-/

noncomputable section

namespace RadiiPolynomial.Parameterization.HomologicalInverse

open lpOneAlg

/-- The Fourier layer with weight `ν^|k|`. -/
abbrev Layer (nu : PosReal) := lpOneAlg ℤ (geomFiberZ ℂ nu)

/-- The homological multiplier at a fixed Taylor shift `ζ` and Fourier mode `k`. -/
def layerDenominator (ω : ℝ) (ζ : ℂ) (k : ℤ) : ℂ :=
  Complex.I * ω * k + ζ

@[simp] theorem layerDenominator_re (ω : ℝ) (ζ : ℂ) (k : ℤ) :
    (layerDenominator ω ζ k).re = ζ.re := by
  simp [layerDenominator, Complex.mul_re]

theorem layerDenominator_ne_zero (ω : ℝ) {ζ : ℂ} (hζ : ζ.re ≠ 0) (k : ℤ) :
    layerDenominator ω ζ k ≠ 0 := by
  intro h
  exact hζ (by simpa using congrArg Complex.re h)

theorem norm_layerDenominator_inv_le (ω : ℝ) {ζ : ℂ} (hζ : ζ.re ≠ 0) (k : ℤ) :
    ‖(layerDenominator ω ζ k)⁻¹‖ ≤ 1 / |ζ.re| := by
  have h : |ζ.re| ≤ ‖layerDenominator ω ζ k‖ := by
    simpa using Complex.abs_re_le_norm (layerDenominator ω ζ k)
  rw [norm_inv, one_div]
  exact inv_anti₀ (abs_pos.mpr hζ) h

/-- Division by the homological symbol, as a diagonal on a Fourier layer. -/
def inverse {w : ℤ → ℝ} [PosWeight w] (ω : ℝ) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    lpOneAlg ℤ (WeightedScalar ℂ w) →L[ℂ] lpOneAlg ℤ (WeightedScalar ℂ w) :=
  diagCLM (fun k => (layerDenominator ω ζ k)⁻¹) (1 / |ζ.re|) (norm_layerDenominator_inv_le ω hζ)

theorem norm_inverse_le {w : ℤ → ℝ} [PosWeight w] (ω : ℝ) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    ‖inverse (w := w) ω hζ‖ ≤ 1 / |ζ.re| :=
  norm_diagCLM_le _ _ _ (by positivity)

theorem toRealSeq_inverse {w : ℤ → ℝ} [PosWeight w] (ω : ℝ) {ζ : ℂ} (hζ : ζ.re ≠ 0)
    (x : lpOneAlg ℤ (WeightedScalar ℂ w)) (k : ℤ) :
    toRealSeq (inverse (w := w) ω hζ x) k = (layerDenominator ω ζ k)⁻¹ * toRealSeq x k :=
  toRealSeq_diagCLM _ _ _ x k

/-- Multiplying an inverse coefficient by the raw homological multiplier recovers the row. -/
theorem layerDenominator_mul_toRealSeq_inverse {w : ℤ → ℝ} [PosWeight w] (ω : ℝ) {ζ : ℂ}
    (hζ : ζ.re ≠ 0) (x : lpOneAlg ℤ (WeightedScalar ℂ w)) (k : ℤ) :
    layerDenominator ω ζ k * toRealSeq (inverse (w := w) ω hζ x) k = toRealSeq x k := by
  rw [toRealSeq_inverse, ← mul_assoc, mul_inv_cancel₀ (layerDenominator_ne_zero ω hζ k), one_mul]

end RadiiPolynomial.Parameterization.HomologicalInverse
