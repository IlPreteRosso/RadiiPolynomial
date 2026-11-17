import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.UnitLift
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character
import RadiiPolynomial.Analysis.NormedAlgebra.ScalarCharacter

/-!
# Scalar characters of the bilateral geometric algebra: the closed annulus

The carrier is the bilateral algebra `lpOneAlg ℤ (geomFiberZ 𝕜 ν)`: index `ℤ`, weight `ν^|k|`,
`1 ≤ ν`. Every statement is about this algebra and its generator `e₁ = single 1 1`.

Contents:

* `lpOneAlg.norm_apply_gen_mem`: over a complete normed field, every algebra homomorphism
  `φ` to `𝕜` has `ν⁻¹ ≤ ‖φ e₁‖ ≤ ν` (the atom bound `norm_apply_single_le` at `±1` and
  `e₁ e₋₁ = 1`).
* `lpOneAlg.annulusEquiv ν`: the plain algebra homomorphisms to `𝕜` correspond to the points of
  the closed annulus `ν⁻¹ ≤ ‖z‖ ≤ ν`; forward `ψ ↦ ψ e₁`, backward `geomUnitLift` at constant
  `1`. `annulusEquiv_apply`, `annulusEquiv_symm_apply_gen`.
* `lpOneAlg.continuousAnnulusEquiv ν`: the continuous form, `autoContEquiv.symm.trans
  (annulusEquiv ν)`, with `continuousAnnulusEquiv_apply`,
  `continuousAnnulusEquiv_symm_apply_gen`.

The equivalences are type equivalences; no topology or algebra structure is put on either side.
Consumer: the disk-times-annulus example `Examples/Characters/DiskAnnulus`.
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

/-! ### The generator value of a scalar character -/

section GeneratorValue

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (ν : PosReal) [Fact (1 ≤ (ν : ℝ))]
variable {F : Type*} [FunLike F (lpOneAlg ℤ (geomFiberZ 𝕜 ν)) 𝕜]
  [AlgHomClass F 𝕜 (lpOneAlg ℤ (geomFiberZ 𝕜 ν)) 𝕜]

/-- Every algebra homomorphism from the bilateral algebra to its complete base field sends the
generator `e₁` into the closed annulus `ν⁻¹ ≤ ‖z‖ ≤ ν`. No continuity of `φ` is assumed. -/
theorem norm_apply_gen_mem (φ : F) :
    (ν : ℝ)⁻¹ ≤ ‖φ (single (E := geomFiberZ 𝕜 ν) (1 : ℤ) (1 : 𝕜))‖ ∧
      ‖φ (single (E := geomFiberZ 𝕜 ν) (1 : ℤ) (1 : 𝕜))‖ ≤ (ν : ℝ) := by
  have hup : ∀ k : ℤ, k.natAbs = 1 →
      ‖φ (single (E := geomFiberZ 𝕜 ν) k (1 : 𝕜))‖ ≤ (ν : ℝ) := fun k hk => by
    have h := norm_apply_single_le φ k
    rwa [geomFiberZ_weight, hk, pow_one] at h
  have hprod : φ (single (E := geomFiberZ 𝕜 ν) (1 : ℤ) (1 : 𝕜)) *
      φ (single (E := geomFiberZ 𝕜 ν) (-1 : ℤ) (1 : 𝕜)) = 1 := by
    rw [← map_mul, single_mul_single, add_neg_cancel, mul_one, ← one_eq_single_zero, map_one]
  refine ⟨?_, hup 1 rfl⟩
  rw [inv_le_iff_one_le_mul₀ ν.coe_pos]
  have h1 : (1 : ℝ) = ‖φ (single (E := geomFiberZ 𝕜 ν) (1 : ℤ) (1 : 𝕜))‖ *
      ‖φ (single (E := geomFiberZ 𝕜 ν) (-1 : ℤ) (1 : 𝕜))‖ := by
    rw [← norm_mul, hprod, norm_one]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hup (-1) rfl) (norm_nonneg _)

end GeneratorValue

/-! ### Scalar characters: the closed annulus -/

section AnnulusCharacters

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (ν : PosReal) [Fact (1 ≤ (ν : ℝ))]

/-- **Scalar characters of the bilateral algebra.** Over a complete normed field, the plain
algebra homomorphisms `lpOneAlg ℤ (geomFiberZ 𝕜 ν) →ₐ[𝕜] 𝕜` correspond to the points of the
closed annulus `ν⁻¹ ≤ ‖z‖ ≤ ν`. Forward: `ψ ↦ ψ e₁` (`norm_apply_gen_mem`). Backward: the unit
lift `geomUnitLift` at `z` with constant `1` (`norm_annulus_zpow_le`), forgetting continuity.
The inverse laws use `bilateralAlgHom_ext` after automatic continuity (`autoContEquiv`). -/
def annulusEquiv :
    (lpOneAlg ℤ (geomFiberZ 𝕜 ν) →ₐ[𝕜] 𝕜) ≃
      {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)} where
  toFun ψ := ⟨ψ (single 1 1), norm_apply_gen_mem ν ψ⟩
  invFun z := (geomUnitLift (𝕜 := 𝕜) ν (Units.mk0 z.1 (ne_zero_of_annulus ν z.2)) 1
    (norm_annulus_zpow_le ν z.2)).toAlgHom
  left_inv ψ := congrArg ContinuousAlgHom.toAlgHom
    (bilateralAlgHom_ext ν (ψ := autoContEquiv ψ)
      (by rw [geomUnitLift_gen, Units.val_mk0]; rfl))
  right_inv z := Subtype.ext (by
    show geomUnitLift (𝕜 := 𝕜) ν (Units.mk0 z.1 (ne_zero_of_annulus ν z.2)) 1
      (norm_annulus_zpow_le ν z.2) (single 1 1) = z.1
    rw [geomUnitLift_gen, Units.val_mk0])

/-- The annulus point of `ψ` is its generator value `ψ e₁`. -/
@[simp] theorem annulusEquiv_apply (ψ : lpOneAlg ℤ (geomFiberZ 𝕜 ν) →ₐ[𝕜] 𝕜) :
    ((annulusEquiv ν ψ : {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) : 𝕜) = ψ (single 1 1) :=
  rfl

/-- The homomorphism of an annulus point `z` sends the generator `e₁` to `z`. -/
@[simp] theorem annulusEquiv_symm_apply_gen (z : {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) :
    (annulusEquiv ν).symm z (single 1 1) = z.1 :=
  congrArg Subtype.val ((annulusEquiv ν).apply_symm_apply z)

/-- The continuous scalar characters of the bilateral algebra correspond to the points of the
closed annulus: `annulusEquiv` composed with `autoContEquiv.symm`. The continuous form is the
one whose inverse is the evaluation constructor itself (the unit lift `geomUnitLift` at
scalars), so it is the uniqueness-and-converse specification of that constructor. -/
def continuousAnnulusEquiv :
    (lpOneAlg ℤ (geomFiberZ 𝕜 ν) →A[𝕜] 𝕜) ≃
      {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)} :=
  autoContEquiv.symm.trans (annulusEquiv ν)

/-- The annulus point of a continuous character `φ` is its generator value `φ e₁`. -/
@[simp] theorem continuousAnnulusEquiv_apply (φ : lpOneAlg ℤ (geomFiberZ 𝕜 ν) →A[𝕜] 𝕜) :
    ((continuousAnnulusEquiv ν φ : {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) : 𝕜) =
      φ (single 1 1) :=
  rfl

/-- The continuous character of an annulus point `z` sends the generator `e₁` to `z`. -/
@[simp] theorem continuousAnnulusEquiv_symm_apply_gen
    (z : {z : 𝕜 // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) :
    (continuousAnnulusEquiv ν).symm z (single 1 1) = z.1 :=
  annulusEquiv_symm_apply_gen ν z

end AnnulusCharacters

end lpOneAlg

end RadiiPolynomial

end
