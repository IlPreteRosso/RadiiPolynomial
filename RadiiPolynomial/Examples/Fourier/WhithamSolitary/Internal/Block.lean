import RadiiPolynomial.Core.Theorem
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (K : Submodule ℝ H) [K.HasOrthogonalProjection]

/-- The head is applied to the head coordinates. The multiplier is projected
onto the tail on output only, so its action on a head input is retained. -/
def block (B : K →L[ℝ] K) (M : H →L[ℝ] H) : H →L[ℝ] H :=
  (K.subtypeL.comp (B.comp K.orthogonalProjectionOnto)) +
    ((ContinuousLinearMap.id ℝ H - K.starProjection).comp M)

theorem project_block (B : K →L[ℝ] K) (M : H →L[ℝ] H) (x : H) :
    K.orthogonalProjectionOnto (block K B M x) = B (K.orthogonalProjectionOnto x) := by
  have h₁ : ∀ v : K, K.orthogonalProjectionOnto (v : H) = v := by
    intro v
    apply Subtype.ext
    exact K.starProjection_eq_self_iff.2 v.2
  simp only [block, add_apply, comp_apply, sub_apply, id_apply, Submodule.subtypeL_apply, map_add, map_sub]
  rw [h₁, show K.starProjection (M x) = (K.orthogonalProjectionOnto (M x) : H) from rfl,
    h₁, sub_self, add_zero]

theorem block_injective (B : K →L[ℝ] K) (M : H →L[ℝ] H)
    (hB : Function.Injective B)
    (hM : ∀ x : H, K.starProjection x = 0 → x ≠ 0 → 0 < ⟪M x, x⟫) :
    Function.Injective (block K B M) := by
  apply (injective_iff_map_eq_zero (block K B M).toLinearMap).2
  intro x hx
  change block K B M x = 0 at hx
  have hz : K.orthogonalProjectionOnto x = 0 := hB (by
    rw [map_zero, ← project_block K B M x, hx, map_zero])
  have hp : K.starProjection x = 0 := congrArg Subtype.val hz
  by_contra hne
  have hc : M x = K.starProjection (M x) := by
    simpa [block, hz] using sub_eq_zero.mp (show M x - K.starProjection (M x) = 0 by
      simpa [block, hz] using hx)
  have hs := K.inner_starProjection_left_eq_right (M x) x
  rw [← hc, hp, inner_zero_right] at hs
  linarith [hM x hp hne]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
