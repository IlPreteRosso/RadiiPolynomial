import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCharacter
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Disk
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Annulus

/-!
# Scalar characters of a disk-times-annulus product algebra

A specialization of the two-factor correspondence `lpOneAlg.prodCharEquiv`. The carrier is the
product algebra `l1Product ℂ (fun n : ℕ => ρ^n) (fun k : ℤ => ν^|k|)` on the index `ℕ × ℤ`,
with `ρ > 0` and `1 ≤ ν`.

Contents (namespace `RadiiPolynomial.DiskAnnulus`):

* `diskAnnulusEquiv ρ ν`: the plain algebra homomorphisms of the product algebra to `ℂ`
  correspond to the pairs (point of the disk `‖z‖ ≤ ρ`, point of the annulus
  `ν⁻¹ ≤ ‖ζ‖ ≤ ν`); it is `prodCharEquiv` followed by `diskEquiv` and `annulusEquiv`.
* `diskAnnulusEquiv_apply_fst`, `diskAnnulusEquiv_apply_snd`: the two coordinates are the
  generator values `ψ e_(1,0)` and `ψ e_(0,1)`.
* `diskAnnulusEquiv_symm_apply_fst`, `diskAnnulusEquiv_symm_apply_snd`: the inverse sends the
  generators `e_(1,0)` and `e_(0,1)` to the two coordinates.

A type equivalence; no topology is put on either side. Terminal module: no library module
imports it.
-/

noncomputable section

namespace RadiiPolynomial

namespace DiskAnnulus

open lpOneAlg

variable (ρ ν : PosReal) [Fact (1 ≤ (ν : ℝ))]

/-- The plain algebra homomorphisms of the product algebra with weights `ρ^n` on `ℕ` and `ν^|k|`
on `ℤ` to `ℂ` correspond to the pairs (point of the disk `‖z‖ ≤ ρ`, point of the annulus
`ν⁻¹ ≤ ‖ζ‖ ≤ ν`). -/
def diskAnnulusEquiv :
    (l1Product ℂ (fun n : ℕ => (ρ : ℝ) ^ n) (fun k : ℤ => (ν : ℝ) ^ k.natAbs) →ₐ[ℂ] ℂ) ≃
      {z : ℂ // ‖z‖ ≤ (ρ : ℝ)} × {z : ℂ // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)} :=
  (prodCharEquiv _ _).trans ((diskEquiv ρ).prodCongr (annulusEquiv ν))

/-- The disk coordinate of `ψ` is `ψ e_(1,0)`. -/
theorem diskAnnulusEquiv_apply_fst
    (ψ : l1Product ℂ (fun n : ℕ => (ρ : ℝ) ^ n) (fun k : ℤ => (ν : ℝ) ^ k.natAbs) →ₐ[ℂ] ℂ) :
    ((diskAnnulusEquiv ρ ν ψ).1 : ℂ) = ψ (single ((1 : ℕ), (0 : ℤ)) 1) := by
  show ψ (embFst (𝕜 := ℂ) _ _ (single 1 1)) = _
  rw [embFst_single]

/-- The annulus coordinate of `ψ` is `ψ e_(0,1)`. -/
theorem diskAnnulusEquiv_apply_snd
    (ψ : l1Product ℂ (fun n : ℕ => (ρ : ℝ) ^ n) (fun k : ℤ => (ν : ℝ) ^ k.natAbs) →ₐ[ℂ] ℂ) :
    ((diskAnnulusEquiv ρ ν ψ).2 : ℂ) = ψ (single ((0 : ℕ), (1 : ℤ)) 1) := by
  show ψ (embSnd (𝕜 := ℂ) _ _ (single 1 1)) = _
  rw [embSnd_single]

/-- The homomorphism of a pair sends `e_(1,0)` to the disk coordinate. -/
theorem diskAnnulusEquiv_symm_apply_fst
    (x : {z : ℂ // ‖z‖ ≤ (ρ : ℝ)} × {z : ℂ // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) :
    (diskAnnulusEquiv ρ ν).symm x (single ((1 : ℕ), (0 : ℤ)) 1) = x.1.1 := by
  show (prodCharEquiv _ _).symm ((diskEquiv ρ).symm x.1, (annulusEquiv ν).symm x.2)
    (single ((1 : ℕ), (0 : ℤ)) 1) = x.1.1
  rw [prodCharEquiv_symm_apply_single]
  dsimp only
  rw [diskEquiv_symm_apply_gen, ← one_eq_single_zero, map_one, mul_one]

/-- The homomorphism of a pair sends `e_(0,1)` to the annulus coordinate. -/
theorem diskAnnulusEquiv_symm_apply_snd
    (x : {z : ℂ // ‖z‖ ≤ (ρ : ℝ)} × {z : ℂ // (ν : ℝ)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (ν : ℝ)}) :
    (diskAnnulusEquiv ρ ν).symm x (single ((0 : ℕ), (1 : ℤ)) 1) = x.2.1 := by
  show (prodCharEquiv _ _).symm ((diskEquiv ρ).symm x.1, (annulusEquiv ν).symm x.2)
    (single ((0 : ℕ), (1 : ℤ)) 1) = x.2.1
  rw [prodCharEquiv_symm_apply_single]
  dsimp only
  rw [annulusEquiv_symm_apply_gen, ← one_eq_single_zero, map_one, one_mul]

end DiskAnnulus

end RadiiPolynomial

end
