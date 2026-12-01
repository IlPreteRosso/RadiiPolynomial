import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block

noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (K : Submodule ℝ H) [K.HasOrthogonalProjection]

/-- A coarse bound requiring only a head norm and a multiplier norm.
This suffices for an independent curvature check with relaxed constants. -/
theorem block_norm_le_of {C M₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M₀)
    (B : K →L[ℝ] K) (M : H →L[ℝ] H)
    (hB : ∀ x, ‖B x‖ ≤ C*‖x‖) (hMo : ‖M‖ ≤ M₀) :
    ‖block K B M‖ ≤ C+M₀ := by
  apply (block K B M).opNorm_le_bound (add_nonneg hC hM)
  intro x
  let h := K.subtypeL (B (K.orthogonalProjectionOnto x))
  have hh : ‖h‖ ≤ C*‖x‖ := (hB _).trans (mul_le_mul_of_nonneg_left
    (K.norm_orthogonalProjectionOnto_apply_le x) hC)
  have hc : ‖Kᗮ.starProjection (M x)‖ ≤ M₀ * ‖x‖ :=
    (Kᗮ.norm_starProjection_apply_le _).trans
      ((M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hMo (norm_nonneg x)))
  have he : block K B M x = h + Kᗮ.starProjection (M x) := by
    rw [Submodule.starProjection_orthogonal]
    rfl
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hh hc)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
