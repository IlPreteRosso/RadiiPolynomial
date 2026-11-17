import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Aeval
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character
import RadiiPolynomial.Analysis.NormedAlgebra.ScalarCharacter

/-!
# Scalar characters of the geometric algebra on `ℕ`: the closed disk

The carrier is the geometric algebra `lpOneAlg ℕ (geomFiber 𝕜 ν)`: index `ℕ`, weight `νⁿ`,
any `ν > 0`. Every statement is about this algebra and its generator `e₁ = single 1 1`.

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `diskEquiv ν`: over a complete normed field `𝕜`, the type equivalence between the plain
  algebra homomorphisms `lpOneAlg ℕ (geomFiber 𝕜 ν) →ₐ[𝕜] 𝕜` and the closed disk `‖z‖ ≤ ν`:
  forward `ψ ↦ ψ e₁` (the atom bound `norm_apply_single_le`), backward
  `geomAeval_of_norm_le`; `diskEquiv_apply` and `diskEquiv_symm_apply_gen` are its two
  generator laws.

The equivalence is a type equivalence; no topology or algebra structure is put on either side.
Consumer: the disk-times-annulus example `Examples/Characters/DiskAnnulus`.
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

/-! ### Scalar characters: the closed disk -/

section Disk

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (ν : PosReal)

/-- **Scalar characters of the geometric algebra on `ℕ`.** Over a complete normed field, the
plain algebra homomorphisms `lpOneAlg ℕ (geomFiber 𝕜 ν) →ₐ[𝕜] 𝕜` correspond to the points of
the closed disk `‖z‖ ≤ ν` (any `ν > 0`). Forward: `ψ ↦ ψ e₁`, bounded by the atom bound
`norm_apply_single_le`. Backward: `geomAeval_of_norm_le`. The inverse laws use
`geomAlgHom_ext` after automatic continuity (`autoContEquiv`). A type equivalence; no topology
is put on either side. -/
def diskEquiv : (lpOneAlg ℕ (geomFiber 𝕜 ν) →ₐ[𝕜] 𝕜) ≃ {z : 𝕜 // ‖z‖ ≤ (ν : ℝ)} where
  toFun ψ := ⟨ψ (single 1 1),
    (norm_apply_single_le ψ 1).trans_eq (by rw [geomFiber_weight, pow_one])⟩
  invFun z := (geomAeval_of_norm_le 𝕜 ν z.1 z.2).toAlgHom
  left_inv ψ := congrArg ContinuousAlgHom.toAlgHom
    (geomAlgHom_ext ν (ψ := autoContEquiv ψ) (by rw [geomAeval_of_norm_le_gen]; rfl))
  right_inv z := Subtype.ext (geomAeval_of_norm_le_gen 𝕜 ν z.1 z.2)

/-- The disk point of `ψ` is its generator value `ψ e₁`. -/
@[simp] theorem diskEquiv_apply (ψ : lpOneAlg ℕ (geomFiber 𝕜 ν) →ₐ[𝕜] 𝕜) :
    ((diskEquiv ν ψ : {z : 𝕜 // ‖z‖ ≤ (ν : ℝ)}) : 𝕜) = ψ (single 1 1) :=
  rfl

/-- The homomorphism of a disk point `z` sends the generator `e₁` to `z`. -/
@[simp] theorem diskEquiv_symm_apply_gen (z : {z : 𝕜 // ‖z‖ ≤ (ν : ℝ)}) :
    (diskEquiv ν).symm z (single 1 1) = z.1 :=
  congrArg Subtype.val ((diskEquiv ν).apply_symm_apply z)

end Disk

end lpOneAlg

end RadiiPolynomial

end
