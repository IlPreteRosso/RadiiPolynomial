import RadiiPolynomial.Algebra.Convolution.Basic
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

/-!
# Polynomial evaluation by raw convolution

Interpret `CompPoly` on coefficient families over an additive monoid. Constants are supported
at zero, and multiplication uses the totalized additive ring convolution. The operation takes
raw coefficient families, without a weighted-space or summability premise.

The declaration keeps the namespace `RadiiPolynomial.Fourier.PolynomialFace` of its original
Fourier consumer.
-/

open scoped DiscreteConvolution
open MvPolyBridge

noncomputable section

namespace RadiiPolynomial.Fourier.PolynomialFace

section RawEval

variable {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜] {M : Type*} [AddMonoid M]
  [DecidableEq M] {L : ℕ}

/-- **The raw convolution polynomial**: `P` evaluated on coefficient families `c : Fin L → M → 𝕜`,
with the convolution `⋆ᵣ₊` as product, `r δ₀` for a constant `r` and the real scalar action. -/
def rawEval : CompPoly L → (Fin L → M → 𝕜) → M → 𝕜
  | .C r, _ => Pi.single 0 (algebraMap ℝ 𝕜 ((r : ℚ) : ℝ))
  | .X i, c => c i
  | .add P Q, c => rawEval P c + rawEval Q c
  | .sub P Q, c => rawEval P c - rawEval Q c
  | .mul P Q, c => rawEval P c ⋆ᵣ₊ rawEval Q c
  | .neg P, c => -rawEval P c
  | .smul r P, c => algebraMap ℝ 𝕜 ((r : ℚ) : ℝ) • rawEval P c

end RawEval

end RadiiPolynomial.Fourier.PolynomialFace

end
