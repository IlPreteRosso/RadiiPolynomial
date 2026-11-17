import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Plain and continuous scalar characters

For a complete normed algebra `A` over a normed field `𝕜`, the plain scalar characters
`A →ₐ[𝕜] 𝕜` and the continuous ones `A →A[𝕜] 𝕜` are the same set, by Mathlib's automatic
continuity of scalar algebra homomorphisms (`map_continuous`).

Contents (namespace `RadiiPolynomial`):

* `autoContEquiv : (A →ₐ[𝕜] 𝕜) ≃ (A →A[𝕜] 𝕜)`: forward bundles the automatic continuity,
  backward forgets it; both inverse laws hold by `rfl`. No new continuity argument.

Consumers: the product character correspondence (`WeightedL1/ProductCharacter`), the annulus
correspondence (`Chebyshev/Annulus`) and the disk correspondence (`Geometric/Disk`).
-/

noncomputable section

namespace RadiiPolynomial

section AutoCont

variable {𝕜 : Type*} [NormedField 𝕜]
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- **Plain and continuous scalar characters agree.** For a complete normed `𝕜`-algebra `A`,
the plain algebra homomorphisms `A →ₐ[𝕜] 𝕜` and the continuous ones `A →A[𝕜] 𝕜` are the same
maps: the forward map bundles Mathlib's automatic continuity (`map_continuous`), the backward
map forgets it; both inverse laws hold by `rfl`. -/
def autoContEquiv : (A →ₐ[𝕜] 𝕜) ≃ (A →A[𝕜] 𝕜) where
  toFun ψ := ⟨ψ, map_continuous ψ⟩
  invFun φ := φ.toAlgHom
  left_inv _ := rfl
  right_inv _ := rfl

end AutoCont

end RadiiPolynomial

end
