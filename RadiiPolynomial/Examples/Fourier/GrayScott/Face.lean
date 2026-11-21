import RadiiPolynomial.Examples.Fourier.GrayScott.Certificate

/-!
# Forced Gray–Scott: one unique zero of the original Fourier equations

One application of the public multi-species system theorem certifies the mixed
rows `(3R₀ + 4R₁, R₁)` in the original species ball. Their invertible row relation then
returns the zero to the original unsummed equations, for every `|ε| ≤ 1 / 400`.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier

noncomputable section

namespace FourierGrayScott.Face

open Certificate

local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The first-order variation of either mixed cubic at the physical centre. -/
theorem polynomial_variation (i : Fin 2) :
    (fmix i).lipschitzBoundK 1 (FiberTrivialization.weight (E := E) 0)
      ((![1 / 4, 1 / 2] : Fin 2 → ℝ) + fun _ => radius) -
    (fmix i).lipschitzBoundK 1 (FiberTrivialization.weight (E := E) 0)
      (![1 / 4, 1 / 2] : Fin 2 → ℝ) ≤ 253 / 10000 := by
  norm_num [fmix, q, CompPoly.lipschitzBoundK, CompPoly.normBoundK, radius,
    Matrix.vecHead, Matrix.vecTail]

/-- The componentwise norm bounds of the homogeneous centre. -/
theorem centre_bound (i : Fin 2) : ‖xBar i‖ ≤ (![1 / 4, 1 / 2] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num [xBar, norm_single, oneW, norm_div]

/-- The uniform strict radii inequality for the signed amplitude range. -/
theorem radii_negative (ε : ℝ) (he : |ε| ≤ 1 / 400) :
    generalRadiiPolynomial ((12 / 13) * |ε|) 0 (6 / 13) (fun _ => 759 / 50) radius < 0 := by
  unfold generalRadiiPolynomial radius
  nlinarith

/-- For the chosen uniform amplitude range `|ε| ≤ 1/400`, the original unsummed Fourier
equations have exactly one coefficient zero in the closed ball of radius `1/100` about
`(¼ δ₀, ½ δ₀)`, for the maximum over the two species of the unweighted complex `ℓ¹` norms.
Uniqueness is among all complex coefficient zeros in this ball. The proof uses one system
certificate with the complete preconditioner bound six. -/
theorem existsUnique_original (ε : ℝ) (he : |ε| ≤ 1 / 400) :
    ∃! a ∈ closedBall xBar radius, raw ε a = 0 := by
  have hz : ∃! a ∈ closedBall xBar radius, law ε a = 0 := by
    apply PolynomialSystem.existsUnique_rawF rowBound head μmix tail_bdd Mh fmix (gmix ε) Lc
      head_preserved det_unit (Y₀ := (12 / 13) * |ε|) (Z₀ := 0) (Z₁ := 6 / 13)
      (Z₂ := 759 / 50) (Λb := 6) (N := 253 / 10000) (β := ![1 / 4, 1 / 2])
      (δ := fun _ => radius) (by norm_num [radius])
    · exact norm_G_le ε
    · rw [head_exact, sub_self, norm_zero]
    · exact norm_Z1_le
    · exact polynomial_variation
    · exact centre_bound
    · intro i; exact le_rfl
    · exact norm_AX_le
    · norm_num [radius]
    · exact radii_negative ε he
  simpa only [law_zero_iff] using hz

end FourierGrayScott.Face
