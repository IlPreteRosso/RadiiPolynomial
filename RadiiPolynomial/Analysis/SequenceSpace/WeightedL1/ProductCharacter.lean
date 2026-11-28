import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character
import RadiiPolynomial.Analysis.NormedAlgebra.ScalarCharacter

/-!
# Scalar characters of the weighted ℓ¹ product

The family `prodChar χ₁ χ₂` multiplies the values of the two scalar families at
`(m, n)`. For unital multiplicative families bounded by their factor weights,
`lpOneAlg.tensorCharEval` sends the atom `e_(m,n)` to `χ₁ m * χ₂ n`.

The equivalences `lpOneAlg.prodCharEquiv` and `lpOneAlg.continuousProdCharEquiv`
restrict a character along the factor embeddings. Their inverses evaluate the product
carrier at the families obtained from the two factor characters.
-/

noncomputable section

namespace RadiiPolynomial

section ProdChar

variable {𝕜 : Type*} [NormedField 𝕜] {M N : Type*}

/-- The product family `(m, n) ↦ χ₁ m * χ₂ n` of two families `χ₁ : M → 𝕜`, `χ₂ : N → 𝕜`. -/
def prodChar (χ₁ : M → 𝕜) (χ₂ : N → 𝕜) (p : M × N) : 𝕜 := χ₁ p.1 * χ₂ p.2

/-- Unit law: if `χ₁ 0 = 1` and `χ₂ 0 = 1`, then `prodChar χ₁ χ₂ 0 = 1`. -/
theorem prodChar_zero [Zero M] [Zero N] (χ₁ : M → 𝕜) (χ₂ : N → 𝕜)
    (h10 : χ₁ 0 = 1) (h20 : χ₂ 0 = 1) : prodChar χ₁ χ₂ 0 = 1 := by
  show χ₁ 0 * χ₂ 0 = 1
  rw [h10, h20, one_mul]

/-- Product law: if `χ₁` and `χ₂` are multiplicative, so is `prodChar χ₁ χ₂`. -/
theorem prodChar_add [Add M] [Add N] (χ₁ : M → 𝕜) (χ₂ : N → 𝕜)
    (h1mul : ∀ m m', χ₁ (m + m') = χ₁ m * χ₁ m') (h2mul : ∀ n n', χ₂ (n + n') = χ₂ n * χ₂ n')
    (p q : M × N) : prodChar χ₁ χ₂ (p + q) = prodChar χ₁ χ₂ p * prodChar χ₁ χ₂ q := by
  show χ₁ (p + q).1 * χ₂ (p + q).2 = χ₁ p.1 * χ₂ p.2 * (χ₁ q.1 * χ₂ q.2)
  rw [Prod.fst_add, Prod.snd_add, h1mul, h2mul, mul_mul_mul_comm]

/-- Weight bound: `‖χ₁ m‖ ≤ u m` and `‖χ₂ n‖ ≤ v n` give
`‖prodChar χ₁ χ₂ p‖ ≤ prodWeight u v p` (no index structure and no weight class: `0 ≤ u m`
follows from `‖χ₁ m‖ ≤ u m`). -/
theorem norm_prodChar_le (u : M → ℝ) (v : N → ℝ)
    (χ₁ : M → 𝕜) (χ₂ : N → 𝕜) (h1 : ∀ m, ‖χ₁ m‖ ≤ u m) (h2 : ∀ n, ‖χ₂ n‖ ≤ v n) (p : M × N) :
    ‖prodChar χ₁ χ₂ p‖ ≤ prodWeight u v p := by
  show ‖χ₁ p.1 * χ₂ p.2‖ ≤ u p.1 * v p.2
  rw [norm_mul]
  exact mul_le_mul (h1 p.1) (h2 p.2) (norm_nonneg _) ((norm_nonneg _).trans (h1 p.1))

end ProdChar

namespace lpOneAlg

section ProductCharacter

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
variable (u : M → ℝ) (v : N → ℝ) [SubMulWeightBase u] [SubMulWeightBase v]

/-- Evaluation of the product carrier at the product `prodChar χ₁ χ₂` of a unital multiplicative
family `χ₁` dominated by `u` and a unital multiplicative family `χ₂` dominated by `v`:
`e_(m,n) ↦ χ₁ m * χ₂ n`. It is `charEval` at `prodChar χ₁ χ₂`. -/
abbrev tensorCharEval (χ₁ : M → 𝕜) (h10 : χ₁ 0 = 1)
    (h1mul : ∀ m m', χ₁ (m + m') = χ₁ m * χ₁ m') (h1 : ∀ m, ‖χ₁ m‖ ≤ u m) (χ₂ : N → 𝕜)
    (h20 : χ₂ 0 = 1) (h2mul : ∀ n n', χ₂ (n + n') = χ₂ n * χ₂ n') (h2 : ∀ n, ‖χ₂ n‖ ≤ v n) :
    l1Product 𝕜 u v →A[𝕜] 𝕜 :=
  charEval (prodWeight u v) (prodChar χ₁ χ₂) (prodChar_zero χ₁ χ₂ h10 h20)
    (prodChar_add χ₁ χ₂ h1mul h2mul) (norm_prodChar_le u v χ₁ χ₂ h1 h2)

/-- The algebra homomorphism of the product carrier attached to factor homomorphisms `φ₁`, `φ₂`:
`tensorCharEval` at the atom families `m ↦ φ₁ e_m` and `n ↦ φ₂ e_n`. -/
def prodCharHom (φ₁ : lpOneAlg M (WeightedScalar 𝕜 u) →ₐ[𝕜] 𝕜)
    (φ₂ : lpOneAlg N (WeightedScalar 𝕜 v) →ₐ[𝕜] 𝕜) : l1Product 𝕜 u v →ₐ[𝕜] 𝕜 :=
  (tensorCharEval u v (fun m => φ₁ (single m 1))
    (continuousAlgHom_single_zero (autoContEquiv φ₁))
    (continuousAlgHom_single_add (autoContEquiv φ₁))
    (fun m => (norm_apply_single_le φ₁ m).trans_eq
      (WeightedScalar.fiberTrivialization_weight m))
    (fun n => φ₂ (single n 1))
    (continuousAlgHom_single_zero (autoContEquiv φ₂))
    (continuousAlgHom_single_add (autoContEquiv φ₂))
    (fun n => (norm_apply_single_le φ₂ n).trans_eq
      (WeightedScalar.fiberTrivialization_weight n))).toAlgHom

/-- Atom law of `prodCharHom`: `e_(m,n) ↦ φ₁ e_m * φ₂ e_n`. -/
@[simp] theorem prodCharHom_single (φ₁ : lpOneAlg M (WeightedScalar 𝕜 u) →ₐ[𝕜] 𝕜)
    (φ₂ : lpOneAlg N (WeightedScalar 𝕜 v) →ₐ[𝕜] 𝕜) (m : M) (n : N) :
    prodCharHom u v φ₁ φ₂ (single (m, n) 1) = φ₁ (single m 1) * φ₂ (single n 1) :=
  charEval_single _ _ _ _ _ (m, n)

/-- **Characters of the product carrier.** The algebra homomorphisms `l1Product 𝕜 u v → 𝕜`
correspond to the pairs of algebra homomorphisms of the two factors. Forward: composition with
`embFst`, `embSnd`; backward: `prodCharHom`. -/
def prodCharEquiv :
    (l1Product 𝕜 u v →ₐ[𝕜] 𝕜) ≃
      (lpOneAlg M (WeightedScalar 𝕜 u) →ₐ[𝕜] 𝕜) × (lpOneAlg N (WeightedScalar 𝕜 v) →ₐ[𝕜] 𝕜) where
  toFun ψ := (ψ.comp (embFst (𝕜 := 𝕜) u v).toAlgHom, ψ.comp (embSnd (𝕜 := 𝕜) u v).toAlgHom)
  invFun φ := prodCharHom u v φ.1 φ.2
  left_inv ψ := autoContEquiv.injective
    (continuousAlgHom_ext fun p => by
      obtain ⟨m, n⟩ := p
      show prodCharHom u v _ _ (single (m, n) 1) = ψ (single (m, n) 1)
      rw [prodCharHom_single, AlgHom.comp_apply, AlgHom.comp_apply]
      simp only [ContinuousAlgHom.coe_coe]
      rw [← map_mul, embFst_single_mul_embSnd_single])
  right_inv φ := Prod.ext
    (autoContEquiv.injective (continuousAlgHom_ext fun m => by
      show prodCharHom u v φ.1 φ.2 (embFst (𝕜 := 𝕜) u v (single m 1)) = φ.1 (single m 1)
      rw [embFst_single, prodCharHom_single, ← one_eq_single_zero, map_one, mul_one]))
    (autoContEquiv.injective (continuousAlgHom_ext fun n => by
      show prodCharHom u v φ.1 φ.2 (embSnd (𝕜 := 𝕜) u v (single n 1)) = φ.2 (single n 1)
      rw [embSnd_single, prodCharHom_single, ← one_eq_single_zero, map_one, one_mul]))

/-- Forward law: `ψ ↦ (ψ ∘ embFst, ψ ∘ embSnd)`. -/
@[simp] theorem prodCharEquiv_apply (ψ : l1Product 𝕜 u v →ₐ[𝕜] 𝕜) :
    prodCharEquiv u v ψ
      = (ψ.comp (embFst (𝕜 := 𝕜) u v).toAlgHom, ψ.comp (embSnd (𝕜 := 𝕜) u v).toAlgHom) :=
  rfl

/-- Inverse law on atoms: `e_(m,n) ↦ φ.1 e_m * φ.2 e_n`. -/
@[simp] theorem prodCharEquiv_symm_apply_single
    (φ : (lpOneAlg M (WeightedScalar 𝕜 u) →ₐ[𝕜] 𝕜) × (lpOneAlg N (WeightedScalar 𝕜 v) →ₐ[𝕜] 𝕜))
    (m : M) (n : N) :
    (prodCharEquiv u v).symm φ (single (m, n) 1) = φ.1 (single m 1) * φ.2 (single n 1) :=
  prodCharHom_single u v φ.1 φ.2 m n

/-- **Continuous characters of the product carrier**: `prodCharEquiv` transported along
`autoContEquiv` on the product carrier and on both factors. The continuous form is the one whose
inverse is the evaluation constructor itself (`tensorCharEval` of a pair), so it is the
uniqueness-and-converse specification of that constructor. -/
def continuousProdCharEquiv :
    (l1Product 𝕜 u v →A[𝕜] 𝕜) ≃
      (lpOneAlg M (WeightedScalar 𝕜 u) →A[𝕜] 𝕜) × (lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] 𝕜) :=
  autoContEquiv.symm.trans ((prodCharEquiv u v).trans (autoContEquiv.prodCongr autoContEquiv))

/-- Forward law: `φ ↦ (φ ∘ embFst, φ ∘ embSnd)`. -/
@[simp] theorem continuousProdCharEquiv_apply (φ : l1Product 𝕜 u v →A[𝕜] 𝕜) :
    continuousProdCharEquiv u v φ = (φ.comp (embFst (𝕜 := 𝕜) u v), φ.comp (embSnd (𝕜 := 𝕜) u v)) :=
  rfl

/-- Inverse law on atoms: `e_(m,n) ↦ φ.1 e_m * φ.2 e_n`. -/
@[simp] theorem continuousProdCharEquiv_symm_apply_single
    (φ : (lpOneAlg M (WeightedScalar 𝕜 u) →A[𝕜] 𝕜) × (lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] 𝕜))
    (m : M) (n : N) :
    (continuousProdCharEquiv u v).symm φ (single (m, n) 1) = φ.1 (single m 1) * φ.2 (single n 1) :=
  prodCharEquiv_symm_apply_single u v (φ.1.toAlgHom, φ.2.toAlgHom) m n

end ProductCharacter

end lpOneAlg

end RadiiPolynomial

end
