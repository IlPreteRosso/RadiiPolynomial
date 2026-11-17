import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Anchored primitives intertwined by an algebra homomorphism

Let `𝕜` be a normed field, `A` and `A'` seminormed `𝕜`-algebras, `ψ : A →A[𝕜] A'` a continuous unital
algebra homomorphism, and `J : A →L[𝕜] A`, `J' : A' →L[𝕜] A'` continuous linear "primitives". The
module states when `ψ` intertwines the
two primitives up to a scalar, in the division-free form `c • (J' ∘ ψ) = ψ ∘ J`.

* `apply_one_eq_smul_of_comp_eq_smul`: `J' ∘ ψ = λ • (ψ ∘ J)` gives `J' 1 = λ • ψ (J 1)`; no hypothesis.
* `ne_zero_and_map_apply_one_eq_inv_smul_of_comp_eq_smul`: with `J' 1 ≠ 0`, the same equation gives `λ ≠ 0` and
  `ψ (J 1) = λ⁻¹ • J' 1`.
* `map_apply_one_eq_smul_of_smul_comp_eq`: necessity, `c • (J' ∘ ψ) = ψ ∘ J` gives the generator equation
  `ψ (J 1) = c • J' 1` (test at `1`); no hypothesis on `c`.
* `smul_comp_eq_of_map_apply_one_eq`: sufficiency, under density of the span of the powers of `J 1` in `A`
  and the power laws `J (J 1 ^ n) = (n + 1)⁻¹ • J 1 ^ (n + 1)`,
  `J' (J' 1 ^ n) = (n + 1)⁻¹ • J' 1 ^ (n + 1)`, the generator equation gives
  `c • (J' ∘ ψ) = ψ ∘ J`, for every `c` (`c = 0` included); the target is separated.
* `smul_comp_eq_iff_map_apply_one_eq`: under the same density and power laws, the equivalence of the two.
* `comp_eq_inv_smul_iff_smul_comp_eq`: for `c ≠ 0`, `J' ∘ ψ = c⁻¹ • (ψ ∘ J)` is equivalent to
  `c • (J' ∘ ψ) = ψ ∘ J`.

Scope. The maps are continuous maps over a normed field; continuity is not a norm bound at this
generality. The power laws are premises, not a construction of an integral. No completeness,
commutativity or unit-norm assumption; no target density. The source and the target are
seminormed rings, except that sufficiency and the equivalence take a normed (separated) target.

Consumed by the affine substitutions of `CrossGeometry/Affine`
(`smul_chebPrimitive_comp_affineSubst`).
-/

namespace RadiiPolynomial.AnchoredPrimitive

section Unit

variable {𝕜 : Type*} [NormedField 𝕜] {A A' : Type*} [SeminormedRing A] [NormedAlgebra 𝕜 A]
  [SeminormedRing A'] [NormedAlgebra 𝕜 A']
  (ψ : A →A[𝕜] A') (J : A →L[𝕜] A) (J' : A' →L[𝕜] A')

/-- **The unit equation.** `J' ∘ ψ = λ • (ψ ∘ J)` gives `J' 1 = λ • ψ (J 1)`; no hypothesis
on `λ`. -/
theorem apply_one_eq_smul_of_comp_eq_smul {lam : 𝕜}
    (hJ : J'.comp ψ.toContinuousLinearMap = lam • ψ.toContinuousLinearMap.comp J) :
    J' 1 = lam • ψ (J 1) := by
  have h : J' (ψ 1) = lam • ψ (J 1) := DFunLike.congr_fun hJ 1
  rwa [map_one] at h

/-- **The scalar form.** With the explicit nondegeneracy `J' 1 ≠ 0`, the scalar intertwining
`J' ∘ ψ = λ • (ψ ∘ J)` forces `λ ≠ 0` and `ψ (J 1) = λ⁻¹ • J' 1`. -/
theorem ne_zero_and_map_apply_one_eq_inv_smul_of_comp_eq_smul {lam : 𝕜}
    (hJ : J'.comp ψ.toContinuousLinearMap = lam • ψ.toContinuousLinearMap.comp J)
    (hne : J' 1 ≠ 0) :
    lam ≠ 0 ∧ ψ (J 1) = lam⁻¹ • J' 1 := by
  have h := apply_one_eq_smul_of_comp_eq_smul ψ J J' hJ
  have hlam : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact hne h
  exact ⟨hlam, by rw [h, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩

/-- **Necessity (division-free).** `c • (J' ∘ ψ) = ψ ∘ J` gives `ψ (J 1) = c • J' 1` (test at
`1`); no density, no power law, no hypothesis on `c`. -/
theorem map_apply_one_eq_smul_of_smul_comp_eq {c : 𝕜}
    (hJ : c • J'.comp ψ.toContinuousLinearMap = ψ.toContinuousLinearMap.comp J) :
    ψ (J 1) = c • J' 1 := by
  have h : c • J' (ψ 1) = ψ (J 1) := DFunLike.congr_fun hJ 1
  rw [map_one] at h
  exact h.symm

/-- **The bridge between the two forms.** For `c ≠ 0`:
`J' ∘ ψ = c⁻¹ • (ψ ∘ J) ↔ c • (J' ∘ ψ) = ψ ∘ J` (the scalar of the scalar form is `λ = 1/c`). -/
theorem comp_eq_inv_smul_iff_smul_comp_eq {c : 𝕜} (hc : c ≠ 0) :
    J'.comp ψ.toContinuousLinearMap = c⁻¹ • ψ.toContinuousLinearMap.comp J ↔
      c • J'.comp ψ.toContinuousLinearMap = ψ.toContinuousLinearMap.comp J := by
  constructor
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · intro h
    rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Unit

section Dense

variable {𝕜 : Type*} [NormedField 𝕜] {A A' : Type*} [SeminormedRing A] [NormedAlgebra 𝕜 A]
  [NormedRing A'] [NormedAlgebra 𝕜 A']
  (ψ : A →A[𝕜] A') (J : A →L[𝕜] A) (J' : A' →L[𝕜] A')

/-- **Sufficiency (division-free).** If the span of the powers of `J 1` is dense in `A` and
both primitives satisfy the power law, the generator equation `ψ (J 1) = c • J' 1` gives
`c • (J' ∘ ψ) = ψ ∘ J`, for every `c` (`c = 0` included). No target density, no completeness. -/
theorem smul_comp_eq_of_map_apply_one_eq {c : 𝕜}
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun n : ℕ => J 1 ^ n) : Set A))
    (hJpow : ∀ n : ℕ, J (J 1 ^ n) = ((n : 𝕜) + 1)⁻¹ • J 1 ^ (n + 1))
    (hJ'pow : ∀ n : ℕ, J' (J' 1 ^ n) = ((n : 𝕜) + 1)⁻¹ • J' 1 ^ (n + 1))
    (hgen : ψ (J 1) = c • J' 1) :
    c • J'.comp ψ.toContinuousLinearMap = ψ.toContinuousLinearMap.comp J := by
  have hp : ∀ m : ℕ, ψ (J 1 ^ m) = c ^ m • J' 1 ^ m := fun m => by
    rw [map_pow, hgen, smul_pow]
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨n, rfl⟩
  show c • J' (ψ (J 1 ^ n)) = ψ (J (J 1 ^ n))
  rw [hp, map_smul, hJ'pow, hJpow, map_smul, hp]
  simp only [smul_smul]
  congr 1
  ring

/-- **The division-free equivalence.** Under source density of the powers of `J 1` and the two
power laws: `c • (J' ∘ ψ) = ψ ∘ J ↔ ψ (J 1) = c • J' 1`. -/
theorem smul_comp_eq_iff_map_apply_one_eq {c : 𝕜}
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun n : ℕ => J 1 ^ n) : Set A))
    (hJpow : ∀ n : ℕ, J (J 1 ^ n) = ((n : 𝕜) + 1)⁻¹ • J 1 ^ (n + 1))
    (hJ'pow : ∀ n : ℕ, J' (J' 1 ^ n) = ((n : 𝕜) + 1)⁻¹ • J' 1 ^ (n + 1)) :
    c • J'.comp ψ.toContinuousLinearMap = ψ.toContinuousLinearMap.comp J ↔
      ψ (J 1) = c • J' 1 :=
  ⟨map_apply_one_eq_smul_of_smul_comp_eq ψ J J', smul_comp_eq_of_map_apply_one_eq ψ J J' hdense hJpow hJ'pow⟩

end Dense

end RadiiPolynomial.AnchoredPrimitive
