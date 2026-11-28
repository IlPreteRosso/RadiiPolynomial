import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Scalar

/-!
# The Taylor time slice of the product carrier

For a type `M` with decidable equality, a positive weight `u` (no index structure) and a radius
`ρ > 0`, the product carrier `l1Product 𝕜 u (n ↦ ρ^n)` holds the series
`∑_(m,n) a_(m,n) tⁿ e_m`, Taylor in the second index. Its slice at a time `t` is the partial
evaluation `t ↦ ∑_(m,n) a_(m,n) tⁿ e_m` of the second index, an element of
`lpOneAlg M (WeightedScalar 𝕜 u)`. The time is projected onto `[-ρ, ρ]` by Mathlib's
`Set.projIcc`, so the slice is defined at every real time and is the evaluation at `t` itself
for `t ∈ [-ρ, ρ]`.

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `geomSliceFam ρ t n = (projIcc (-ρ) ρ _ t)ⁿ` (an `RCLike` field) with the weight bound
  `norm_geomSliceFam_le` (`‖geomSliceFam ρ t n‖ ≤ ρⁿ`).
* `geomSlice u ρ t : l1Product 𝕜 u (n ↦ ρ^n) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u)`, the
  partial evaluation `evalSnd` (`WeightedL1/ProductCarrier`) at the family `geomSliceFam ρ t`, with
  the atom law `geomSlice_single` (`e_(m,n) ↦ geomSliceFam ρ t n • e_m`).

Consumed by the slice law of `CrossGeometry/AffineProduct` and the source curve of `Examples/BBM/TaylorSource`.
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

section GeomSlice

variable {𝕜 : Type*} [RCLike 𝕜]
variable {M : Type*} [DecidableEq M] (u : M → ℝ) [PosWeight u]
variable (ρ : PosReal)

/-- The power family of the Taylor slice at time `t`: `n ↦ τⁿ` with `τ` the projection of `t`
onto `[-ρ, ρ]` (`τ = t` for `t ∈ [-ρ, ρ]`). -/
def geomSliceFam (t : ℝ) (n : ℕ) : 𝕜 :=
  ((Set.projIcc (-(ρ : ℝ)) ρ (neg_le_self ρ.coe_pos.le) t : ℝ) : 𝕜) ^ n

/-- Weight bound of the power family: `‖geomSliceFam ρ t n‖ ≤ ρⁿ`. -/
theorem norm_geomSliceFam_le (t : ℝ) (n : ℕ) :
    ‖geomSliceFam (𝕜 := 𝕜) ρ t n‖ ≤ (ρ : ℝ) ^ n := by
  rw [geomSliceFam, norm_pow, RCLike.norm_ofReal]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr (Set.projIcc (-(ρ : ℝ)) ρ (neg_le_self ρ.coe_pos.le) t).2) n

/-- **The Taylor time slice** at time `t`: the partial evaluation `evalSnd` of the second index
at the power family `geomSliceFam ρ t`, `e_(m,n) ↦ τⁿ e_m` with `τ` the projection of `t` onto
`[-ρ, ρ]`. -/
def geomSlice (t : ℝ) :
    l1Product 𝕜 u (fun n : ℕ => (ρ : ℝ) ^ n) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u) :=
  evalSnd u (fun n : ℕ => (ρ : ℝ) ^ n) (geomSliceFam ρ t) (norm_geomSliceFam_le ρ t)

/-- Atom computation of `geomSlice`: `e_(m,n) ↦ geomSliceFam ρ t n • e_m`. -/
theorem geomSlice_single (t : ℝ) (m : M) (n : ℕ) :
    geomSlice u ρ t (single (m, n) (1 : 𝕜)) = geomSliceFam (𝕜 := 𝕜) ρ t n • single m (1 : 𝕜) :=
  (evalSnd_single _ _ _ _ m n).trans (single_smul (E := WeightedScalar 𝕜 u) m _)

end GeomSlice

end lpOneAlg

end RadiiPolynomial
