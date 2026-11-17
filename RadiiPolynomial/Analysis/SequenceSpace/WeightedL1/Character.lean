import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Scalar characters of a weighted ℓ¹ algebra

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `norm_apply_single_le`: over a complete normed field `𝕜`, an algebra homomorphism
  `φ : lpOneAlg M E → 𝕜` (any `AlgHomClass`; additive index monoid, `lpOneAlgConvCompat`;
  no weight normalization) satisfies `‖φ e_m‖ ≤ ω_m` on every atom `e_m = single m 1`. The
  fibers are complete because the frame identifies each with `𝕜`. Route: Mathlib's
  `AlgHom.apply_mem_spectrum`, `spectrum_subset_quasispectrum` and
  `quasispectrum.norm_le_norm_of_mem` give `‖φ a‖ ≤ ‖a‖`, and `norm_single` evaluates `‖e_m‖`.
* `charEval w χ …`: on the scalar carrier `lpOneAlg P (WeightedScalar 𝕜 w)` (additive commutative
  index monoid, positive submultiplicative weight `w`, complete `𝕜`), the evaluation at a unital
  multiplicative family `χ : P → 𝕜` with `‖χ p‖ ≤ w p`. It is `liftAlgHom` at `χ` with lift
  constant `1`; `charEval_single` is its atom computation.
* `weightedCharEquiv w`: the plain algebra homomorphisms `lpOneAlg P (WeightedScalar 𝕜 w) →ₐ[𝕜] 𝕜`
  correspond to the monoid homomorphisms `χ : Multiplicative P →* 𝕜` with
  `‖χ (ofAdd p)‖ ≤ w p` for every `p`. Forward: the atom family `p ↦ ψ e_p` (bound from
  `norm_apply_single_le`); backward: `charEval`; the inverse laws by `continuousAlgHom_ext`
  after Mathlib's automatic continuity of scalar algebra homomorphisms. Its atom laws
  `weightedCharEquiv_apply_ofAdd`, `weightedCharEquiv_symm_apply_single` specify the
  evaluation construction `charEval`. The weight need not be normalized.

Consumers: the product evaluation (`WeightedL1/Product`) and the product character
correspondence (`WeightedL1/ProductCharacter`). Staged: consumed by the complex Chebyshev
evaluation (`Chebyshev/ComplexEvaluation`).
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

section AtomBound

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [AddMonoid M] [DecidableEq M]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [lpOneAlgConvCompat 𝕜 M E]
variable {F : Type*} [FunLike F (lpOneAlg M E) 𝕜] [AlgHomClass F 𝕜 (lpOneAlg M E) 𝕜]

/-- **Atom bound of a scalar character.** Over a complete normed field, an algebra
homomorphism `φ : lpOneAlg M E → 𝕜` satisfies `‖φ (single m 1)‖ ≤ ω_m` for every index `m`
(additive index monoid; no weight normalization). The fibers are complete: the frame
identifies each fiber with `𝕜` up to the positive factor `ω_m`. -/
theorem norm_apply_single_le (φ : F) (m : M) :
    ‖φ (single (E := E) m (1 : 𝕜))‖ ≤ FiberTrivialization.weight (E := E) m :=
  haveI : ∀ k, CompleteSpace (E k) := fun k => by
    let e : 𝕜 ≃L[𝕜] E k :=
      (FiberTrivialization.equiv (E := E) k).toContinuousLinearEquivOfBounds
        (FiberTrivialization.weight (E := E) k) (FiberTrivialization.weight (E := E) k)⁻¹
        (fun r => by rw [FiberTrivialization.norm_equiv_apply, mul_comm])
        (fun x => by rw [FiberTrivialization.norm_equiv_symm_apply, div_eq_inv_mul])
    exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mp
      inferInstance
  (quasispectrum.norm_le_norm_of_mem
    (spectrum_subset_quasispectrum 𝕜 _ (AlgHom.apply_mem_spectrum φ _))).trans_eq
    (by rw [norm_single, norm_one, one_mul])

end AtomBound

section CharEval

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {P : Type*} [AddCommMonoid P] [DecidableEq P] (w : P → ℝ) [SubMulWeightBase w]

/-- **Evaluation at a character.** For `χ : P → 𝕜` with `χ 0 = 1`,
`χ (p + q) = χ p * χ q` and `‖χ p‖ ≤ w p`, the continuous algebra homomorphism
`lpOneAlg P (WeightedScalar 𝕜 w) →A[𝕜] 𝕜`, `e_p ↦ χ p`. It is `liftAlgHom` at `χ` with lift
constant `1`. -/
def charEval (χ : P → 𝕜) (hχ0 : χ 0 = 1) (hχmul : ∀ p q, χ (p + q) = χ p * χ q)
    (hχ : ∀ p, ‖χ p‖ ≤ w p) : lpOneAlg P (WeightedScalar 𝕜 w) →A[𝕜] 𝕜 :=
  liftAlgHom (E := WeightedScalar 𝕜 w) χ 1
    (fun p => by rw [WeightedScalar.fiberTrivialization_weight, one_mul]; exact hχ p) hχ0 hχmul

/-- Atom computation of `charEval`: `e_p ↦ χ p`. -/
@[simp] theorem charEval_single (χ : P → 𝕜) (hχ0 : χ 0 = 1)
    (hχmul : ∀ p q, χ (p + q) = χ p * χ q) (hχ : ∀ p, ‖χ p‖ ≤ w p) (p : P) :
    charEval w χ hχ0 hχmul hχ (single p 1) = χ p :=
  liftAlgHom_single _ _ _ _ _ p

/-- **Characters of one weighted index.** Over a complete normed field, the plain algebra
homomorphisms `lpOneAlg P (WeightedScalar 𝕜 w) →ₐ[𝕜] 𝕜` correspond to the monoid
homomorphisms `χ : Multiplicative P →* 𝕜` with `‖χ (ofAdd p)‖ ≤ w p` for every `p`
(additive commutative index monoid, positive submultiplicative weight, no normalization).
Forward: `p ↦ ψ e_p`; backward: `charEval`. -/
def weightedCharEquiv :
    (lpOneAlg P (WeightedScalar 𝕜 w) →ₐ[𝕜] 𝕜) ≃
      {χ : Multiplicative P →* 𝕜 // ∀ p : P, ‖χ (Multiplicative.ofAdd p)‖ ≤ w p} where
  toFun ψ :=
    ⟨{ toFun := fun x => ψ (single (Multiplicative.toAdd x) 1)
       map_one' := by
         rw [toAdd_one, ← one_eq_single_zero, map_one]
       map_mul' := fun x y => by
         rw [toAdd_mul, ← map_mul, single_mul_single, mul_one] },
      fun p => (norm_apply_single_le ψ p).trans_eq
        (WeightedScalar.fiberTrivialization_weight p)⟩
  invFun χ :=
    (charEval w (fun p => χ.1 (Multiplicative.ofAdd p)) (by rw [ofAdd_zero, map_one])
      (fun p q => by rw [ofAdd_add, map_mul]) χ.2).toAlgHom
  left_inv ψ := congrArg ContinuousAlgHom.toAlgHom
    (continuousAlgHom_ext (ψ := ⟨ψ, map_continuous ψ⟩) fun p => by
      rw [charEval_single]; rfl)
  right_inv χ := Subtype.ext (MonoidHom.ext fun x => by
    show charEval w (fun p => χ.1 (Multiplicative.ofAdd p)) (by rw [ofAdd_zero, map_one])
      (fun p q => by rw [ofAdd_add, map_mul]) χ.2
      (single (Multiplicative.toAdd x) 1) = χ.1 x
    rw [charEval_single, ofAdd_toAdd])

/-- Atom law, forward: the monoid homomorphism of `ψ` at `ofAdd p` is `ψ e_p`. -/
@[simp] theorem weightedCharEquiv_apply_ofAdd (ψ : lpOneAlg P (WeightedScalar 𝕜 w) →ₐ[𝕜] 𝕜)
    (p : P) :
    (weightedCharEquiv w ψ).1 (Multiplicative.ofAdd p) = ψ (single p 1) :=
  rfl

/-- Atom law, backward: the homomorphism built from `χ` sends `e_p` to `χ (ofAdd p)`. -/
@[simp] theorem weightedCharEquiv_symm_apply_single
    (χ : {χ : Multiplicative P →* 𝕜 // ∀ p : P, ‖χ (Multiplicative.ofAdd p)‖ ≤ w p}) (p : P) :
    (weightedCharEquiv w).symm χ (single p 1) = χ.1 (Multiplicative.ofAdd p) :=
  charEval_single w _ (by rw [ofAdd_zero, map_one]) (fun p q => by rw [ofAdd_add, map_mul]) χ.2 p

end CharEval

end lpOneAlg

end RadiiPolynomial

end
