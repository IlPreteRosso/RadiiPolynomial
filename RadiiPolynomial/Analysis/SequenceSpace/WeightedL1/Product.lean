import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character

/-!
# The weighted ℓ¹ algebra on a product index

For additive commutative monoids `M`, `N` with positive submultiplicative weights
`u : M → ℝ`, `v : N → ℝ`, the product carrier is the weighted ℓ¹ algebra on `M × N` with the
product weight `prodWeight u v`, `(m, n) ↦ u m * v n`.

Contents:

* `l1Product 𝕜 u v`: the abbreviation `lpOneAlg (M × N) (WeightedScalar 𝕜 (prodWeight u v))`;
  every `lpOneAlg` lemma applies to it without unfolding.
* `prodChar χ₁ χ₂`: the family `(m, n) ↦ χ₁ m * χ₂ n` on `M × N`, with its unit law
  `prodChar_zero`, its product law `prodChar_add` and its weight bound `norm_prodChar_le`
  (`‖χ₁ m‖ ≤ u m` and `‖χ₂ n‖ ≤ v n` give `‖prodChar χ₁ χ₂ p‖ ≤ prodWeight u v p`).
* `lpOneAlg.embFst u v`, `lpOneAlg.embSnd u v` (complete normed field `𝕜`): the factor
  embeddings `e_m ↦ e_(m,0)` and `e_n ↦ e_(0,n)` as continuous algebra homomorphisms. Each is
  `liftAlgHom` at lift constant `v 0`, respectively `u 0`: the embeddings carry the other
  weight's value at zero and are not normalized. Atom computations `embFst_single`,
  `embSnd_single`, and the atom product `embFst_single_mul_embSnd_single`
  (`ι₁ e_m * ι₂ e_n = e_(m,n)`). Pure tensors: the coefficient formula
  `toRealSeq_embFst_mul_embSnd` (`(ι₁ b * ι₂ c)_(m,n) = b_m * c_n`) and the norm identity
  `norm_embFst_mul_embSnd` (`‖ι₁ b * ι₂ c‖ = ‖b‖ * ‖c‖`, no normalization of the weights).
  The first embedding alone: the coefficient formula `toRealSeq_embFst`
  (`(ι₁ b)_(m,n) = b_m` if `n = 0`, else `0`), the norm identity `norm_embFst`
  (`‖ι₁ b‖ = v 0 * ‖b‖`), its isometry case `norm_embFst_of_weight_zero` (hypothesis
  `v 0 = 1`) and the bound `norm_embFst_le_of_norm_le` (`‖g‖ ≤ C → ‖ι₁ g‖ ≤ C` under the class
  `NormalizedWeight v`).
* `lpOneAlg.evalSnd u v c hc` (complete normed field; positive weights, no index structure):
  the partial evaluation of the second index at a family `c : N → 𝕜` bounded by the weight
  (`hc : ∀ n, ‖c n‖ ≤ v n`), the continuous linear lift (`liftCLM`, constant `1`, column bound
  `evalSnd_bound`, which needs no completeness) of `e_(m,n) ↦ c n e_m`, with the atom law
  `evalSnd_single`. No character law is assumed of `c`.
* `lpOneAlg.autSnd u v τ hτ`: the index automorphism `e_(m,n) ↦ e_(m, τ n)` of a
  `v`-preserving additive automorphism `τ` of `N` (`autMap` at `id × τ`, through
  `prodWeight_snd`), with `autSnd_single`, `autSnd_comp_embFst` (`autSnd ∘ ι₁ = ι₁`) and its
  pointwise form `autSnd_embFst_apply`, `autSnd_comp_embSnd` (`autSnd ∘ ι₂ = ι₂ ∘ autMap τ _`)
  and its pointwise form `autSnd_embSnd`.
* `lpOneAlg.tensorCharEval u v χ₁ … χ₂ …`: the evaluation of the product carrier at the
  product of two unital multiplicative weight-dominated families, an abbreviation of
  `charEval (prodWeight u v) (prodChar χ₁ χ₂)`; its atom law is `charEval_single`.

Consumers: the product character correspondence (`WeightedL1/ProductCharacter`), the product
map (`WeightedL1/ProductMap`), the product operator (`WeightedL1/ProductOperator`) and the time
slices of the product carrier (`Geometric/ProductSlice`, `Chebyshev/ProductSlice`, both through
`evalSnd`). `norm_embFst_le_of_norm_le` is consumed by `Examples/BBM/TaylorSource.norm_bT_le`.
-/

noncomputable section

namespace RadiiPolynomial

/-- The product carrier `ℓ¹_{u ⊗ v}(M × N; 𝕜)`: the weighted ℓ¹ algebra on `M × N` with the
product weight `(m, n) ↦ u m * v n`. -/
abbrev l1Product (𝕜 : Type*) [NormedField 𝕜] {M N : Type*} (u : M → ℝ) (v : N → ℝ)
    [PosWeight u] [PosWeight v] :=
  lpOneAlg (M × N) (WeightedScalar 𝕜 (prodWeight u v))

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

section Product

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
variable (u : M → ℝ) (v : N → ℝ) [SubMulWeightBase u] [SubMulWeightBase v]

/-- Embedding of the first factor, `e_m ↦ e_(m,0)`: the algebra lift of this atom family at
lift constant `v 0`. Its norm law is the identity `norm_embFst`, `‖embFst u v b‖ = v 0 * ‖b‖`. -/
def embFst : lpOneAlg M (WeightedScalar 𝕜 u) →A[𝕜] l1Product 𝕜 u v :=
  liftAlgHom (E := WeightedScalar 𝕜 u)
    (fun m => single (E := WeightedScalar 𝕜 (prodWeight u v)) (m, (0 : N)) (1 : 𝕜)) (v 0)
    (fun m => by
      rw [norm_single, WeightedScalar.fiberTrivialization_weight, norm_one, one_mul,
        WeightedScalar.fiberTrivialization_weight, prodWeight_apply, mul_comm])
    (one_eq_single_zero (E := WeightedScalar 𝕜 (prodWeight u v))).symm
    (fun m m' => by rw [single_mul_single, Prod.mk_add_mk, add_zero, one_mul])

/-- Embedding of the second factor, `e_n ↦ e_(0,n)`: the algebra lift of this atom family at
lift constant `u 0`, so `‖embSnd u v c‖ ≤ u 0 * ‖c‖`. -/
def embSnd : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] l1Product 𝕜 u v :=
  liftAlgHom (E := WeightedScalar 𝕜 v)
    (fun n => single (E := WeightedScalar 𝕜 (prodWeight u v)) ((0 : M), n) (1 : 𝕜)) (u 0)
    (fun n => by
      rw [norm_single, WeightedScalar.fiberTrivialization_weight, norm_one, one_mul,
        WeightedScalar.fiberTrivialization_weight, prodWeight_apply])
    (one_eq_single_zero (E := WeightedScalar 𝕜 (prodWeight u v))).symm
    (fun n n' => by rw [single_mul_single, Prod.mk_add_mk, add_zero, one_mul])

/-- Atom computation of `embFst`: `e_m ↦ e_(m,0)`. -/
@[simp] theorem embFst_single (m : M) :
    embFst (𝕜 := 𝕜) u v (single m 1) = single (m, (0 : N)) 1 :=
  liftAlgHom_single _ _ _ _ _ m

/-- Atom computation of `embSnd`: `e_n ↦ e_(0,n)`. -/
@[simp] theorem embSnd_single (n : N) :
    embSnd (𝕜 := 𝕜) u v (single n 1) = single ((0 : M), n) 1 :=
  liftAlgHom_single _ _ _ _ _ n

/-- Atom product: `embFst u v e_m * embSnd u v e_n = e_(m,n)`. -/
theorem embFst_single_mul_embSnd_single (m : M) (n : N) :
    embFst (𝕜 := 𝕜) u v (single m 1) * embSnd u v (single n 1) = single (m, n) 1 := by
  rw [embFst_single, embSnd_single, single_mul_single, Prod.mk_add_mk, add_zero, zero_add,
    one_mul]

/-- **Coefficients of a pure tensor**: `(ι₁ b * ι₂ c)_(m,n) = b_m * c_n`. -/
theorem toRealSeq_embFst_mul_embSnd (b : lpOneAlg M (WeightedScalar 𝕜 u))
    (c : lpOneAlg N (WeightedScalar 𝕜 v)) (m : M) (n : N) :
    toRealSeq (embFst u v b * embSnd u v c) (m, n) = toRealSeq b m * toRealSeq c n := by
  let cP : l1Product 𝕜 u v →L[𝕜] 𝕜 :=
    ((FiberTrivialization.equivL (E := WeightedScalar 𝕜 (prodWeight u v)) (m, n)).symm :
      _ →L[𝕜] 𝕜).comp (evalCLM (m, n))
  let cM : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] 𝕜 :=
    ((FiberTrivialization.equivL (E := WeightedScalar 𝕜 u) m).symm : _ →L[𝕜] 𝕜).comp
      (evalCLM m)
  let cN : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] 𝕜 :=
    ((FiberTrivialization.equivL (E := WeightedScalar 𝕜 v) n).symm : _ →L[𝕜] 𝕜).comp
      (evalCLM n)
  have hatom : ∀ (m' : M) (n' : N),
      toRealSeq (embFst (𝕜 := 𝕜) u v (single m' 1) * embSnd u v (single n' 1)) (m, n)
        = toRealSeq (E := WeightedScalar 𝕜 u) (single m' (1 : 𝕜)) m
          * toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n := by
    intro m' n'
    rw [embFst_single_mul_embSnd_single, toRealSeq_single, toRealSeq_single, toRealSeq_single]
    by_cases hm : m = m' <;> by_cases hn : n = n' <;> simp [hm, hn]
  have hb : ∀ n' : N,
      toRealSeq (embFst u v b * embSnd u v (single n' 1)) (m, n)
        = toRealSeq b m * toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n := by
    intro n'
    have hL : cP.comp ((mulRightCLM (embSnd u v (single n' 1))).comp
          (embFst (𝕜 := 𝕜) u v).toContinuousLinearMap)
        = toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n • cM := by
      refine continuousLinearMap_ext fun m' => ?_
      rw [_root_.smul_apply, smul_eq_mul, mul_comm]
      exact hatom m' n'
    have h := DFunLike.congr_fun hL b
    rw [_root_.smul_apply, smul_eq_mul] at h
    exact h.trans (mul_comm _ _)
  have hL : cP.comp ((mulLeftCLM (embFst u v b)).comp (embSnd (𝕜 := 𝕜) u v).toContinuousLinearMap)
      = toRealSeq b m • cN := by
    refine continuousLinearMap_ext fun n' => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    exact hb n'
  have h := DFunLike.congr_fun hL c
  rw [_root_.smul_apply, smul_eq_mul] at h
  exact h

/-- **Norm of a pure tensor**: `‖ι₁ b * ι₂ c‖ = ‖b‖ * ‖c‖`, with no normalization of the
weights. -/
theorem norm_embFst_mul_embSnd (b : lpOneAlg M (WeightedScalar 𝕜 u))
    (c : lpOneAlg N (WeightedScalar 𝕜 v)) :
    ‖embFst u v b * embSnd u v c‖ = ‖b‖ * ‖c‖ := by
  have hpt : ∀ p : M × N, ‖(embFst u v b * embSnd u v c) p‖ = ‖b p.1‖ * ‖c p.2‖ := by
    rintro ⟨m, n⟩
    rw [norm_eq_abs_toReal_mul_weight, toRealSeq_embFst_mul_embSnd,
      norm_eq_abs_toReal_mul_weight b, norm_eq_abs_toReal_mul_weight c]
    simp only [WeightedScalar.fiberTrivialization_weight, prodWeight_apply, norm_mul]
    ring
  rw [norm_eq_tsum, norm_eq_tsum b, norm_eq_tsum c,
    tsum_mul_tsum_of_summable_norm (by simpa using summable_norm b)
      (by simpa using summable_norm c)]
  exact tsum_congr hpt

/-- **Coefficients of the first embedding**: `(ι₁ b)_(m,n) = b_m` if `n = 0`, else `0`. -/
theorem toRealSeq_embFst (b : lpOneAlg M (WeightedScalar 𝕜 u)) (m : M) (n : N) :
    toRealSeq (embFst u v b) (m, n) = if n = 0 then toRealSeq b m else 0 := by
  have h := toRealSeq_embFst_mul_embSnd u v b 1 m n
  rw [map_one, mul_one, one_eq_single_zero (E := WeightedScalar 𝕜 v), toRealSeq_single, mul_ite,
    mul_one, mul_zero] at h
  exact h

/-- **Norm identity of the first embedding**: `‖ι₁ b‖ = v 0 * ‖b‖`, with no normalization of
the weights. -/
theorem norm_embFst (b : lpOneAlg M (WeightedScalar 𝕜 u)) :
    ‖embFst u v b‖ = v 0 * ‖b‖ := by
  simpa only [map_one, mul_one, one_mul, norm_one_eq, WeightedScalar.fiberTrivialization_weight,
    mul_comm] using norm_embFst_mul_embSnd u v b 1

/-- With `v 0 = 1` the first embedding is an isometry: `‖ι₁ b‖ = ‖b‖`. -/
theorem norm_embFst_of_weight_zero (hv0 : v 0 = 1) (b : lpOneAlg M (WeightedScalar 𝕜 u)) :
    ‖embFst u v b‖ = ‖b‖ := by
  rw [norm_embFst, hv0, one_mul]

/-- With a normalized second weight (`NormalizedWeight v`, `v 0 = 1`) the first embedding
preserves a norm bound: `‖g‖ ≤ C → ‖embFst u v g‖ ≤ C`. The geometric weights `n ↦ ρ^n` and
`k ↦ μ^|k|` are instances. -/
theorem norm_embFst_le_of_norm_le [NormalizedWeight v] {g : lpOneAlg M (WeightedScalar 𝕜 u)}
    {C : ℝ} (hg : ‖g‖ ≤ C) : ‖embFst u v g‖ ≤ C :=
  (norm_embFst_of_weight_zero u v NormalizedWeight.weight_zero g).trans_le hg

/-- Evaluation of the product carrier at the product `prodChar χ₁ χ₂` of a unital multiplicative
family `χ₁` dominated by `u` and a unital multiplicative family `χ₂` dominated by `v`:
`e_(m,n) ↦ χ₁ m * χ₂ n`. It is `charEval` at `prodChar χ₁ χ₂`. -/
abbrev tensorCharEval (χ₁ : M → 𝕜) (h10 : χ₁ 0 = 1)
    (h1mul : ∀ m m', χ₁ (m + m') = χ₁ m * χ₁ m') (h1 : ∀ m, ‖χ₁ m‖ ≤ u m) (χ₂ : N → 𝕜)
    (h20 : χ₂ 0 = 1) (h2mul : ∀ n n', χ₂ (n + n') = χ₂ n * χ₂ n') (h2 : ∀ n, ‖χ₂ n‖ ≤ v n) :
    l1Product 𝕜 u v →A[𝕜] 𝕜 :=
  charEval (prodWeight u v) (prodChar χ₁ χ₂) (prodChar_zero χ₁ χ₂ h10 h20)
    (prodChar_add χ₁ χ₂ h1mul h2mul) (norm_prodChar_le u v χ₁ χ₂ h1 h2)

/-- **The second-coordinate index automorphism** `e_(m,n) ↦ e_(m, τ n)` of a `v`-preserving
additive automorphism `τ` of `N` (`hτ : ∀ n, v (τ n) = v n`): `autMap` at `id × τ`. -/
def autSnd (τ : N ≃+ N) (hτ : ∀ n, v (τ n) = v n) : l1Product 𝕜 u v →A[𝕜] l1Product 𝕜 u v :=
  autMap (AddEquiv.prodCongr (AddEquiv.refl M) τ)
    (WeightedScalar.weight_map_le_of_eq (prodWeight_snd u v τ hτ))

section AutSnd

variable (τ : N ≃+ N) (hτ : ∀ n, v (τ n) = v n)

/-- Atom computation of `autSnd`: `e_(m,n) ↦ e_(m, τ n)`. -/
@[simp] theorem autSnd_single (m : M) (n : N) :
    autSnd (𝕜 := 𝕜) u v τ hτ (single (m, n) 1) = single (m, τ n) 1 :=
  autMap_single _ _ (m, n)

/-- `autSnd` fixes the first factor: `autSnd ∘ ι₁ = ι₁`. -/
theorem autSnd_comp_embFst : (autSnd (𝕜 := 𝕜) u v τ hτ).comp (embFst u v) = embFst u v :=
  continuousAlgHom_ext fun m => by
    rw [ContinuousAlgHom.comp_apply, embFst_single, autSnd_single, map_zero]

/-- Pointwise form of `autSnd_comp_embFst`: `autSnd (ι₁ b) = ι₁ b`. -/
theorem autSnd_embFst_apply (b : lpOneAlg M (WeightedScalar 𝕜 u)) :
    autSnd u v τ hτ (embFst u v b) = embFst u v b :=
  DFunLike.congr_fun (autSnd_comp_embFst u v τ hτ) b

/-- `autSnd` acts on the second factor through `autMap τ _` (its hypothesis is
`WeightedScalar.weight_map_le_of_eq hτ`): `autSnd ∘ ι₂ = ι₂ ∘ autMap τ _`. -/
theorem autSnd_comp_embSnd :
    (autSnd (𝕜 := 𝕜) u v τ hτ).comp (embSnd u v)
      = (embSnd u v).comp (autMap τ (WeightedScalar.weight_map_le_of_eq hτ)) :=
  continuousAlgHom_ext fun n => by
    simp only [ContinuousAlgHom.comp_apply, embSnd_single, autSnd_single, autMap_single]

/-- Pointwise form of `autSnd_comp_embSnd`: `autSnd (ι₂ c) = ι₂ (autMap τ _ c)`. -/
theorem autSnd_embSnd (c : lpOneAlg N (WeightedScalar 𝕜 v)) :
    autSnd u v τ hτ (embSnd u v c)
      = embSnd u v (autMap τ (WeightedScalar.weight_map_le_of_eq hτ) c) :=
  DFunLike.congr_fun (autSnd_comp_embSnd u v τ hτ) c

end AutSnd

end Product

section EvalSnd

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [DecidableEq M] [DecidableEq N]
variable (u : M → ℝ) (v : N → ℝ) [PosWeight u] [PosWeight v]

omit [CompleteSpace 𝕜] [DecidableEq N] in
/-- Column bound of the partial evaluation: for a family `χ : N → 𝕜` with `‖χ n‖ ≤ v n`,
`‖χ n e_m‖ ≤ 1 * (u m * v n)`, the frame weight of the product carrier at `(m, n)` (positive
weights; no completeness, no index structure). -/
theorem evalSnd_bound (χ : N → 𝕜) (hχ : ∀ n, ‖χ n‖ ≤ v n) (p : M × N) :
    ‖single (E := WeightedScalar 𝕜 u) p.1 (χ p.2)‖
      ≤ 1 * FiberTrivialization.weight (E := WeightedScalar 𝕜 (prodWeight u v)) p := by
  simp only [norm_single, WeightedScalar.fiberTrivialization_weight, one_mul]
  exact (mul_le_mul_of_nonneg_right (hχ p.2) (PosWeight.weight_nonneg (w := u) p.1)).trans_eq
    (mul_comm _ _)

/-- **Partial evaluation of the second index** at a family `c : N → 𝕜` bounded by the weight
(`hc : ∀ n, ‖c n‖ ≤ v n`): the continuous linear lift of `e_(m,n) ↦ c n e_m` at constant `1`
(complete normed field, positive weights, no index structure). No character law is assumed of
`c`. -/
def evalSnd (c : N → 𝕜) (hc : ∀ n, ‖c n‖ ≤ v n) :
    l1Product 𝕜 u v →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u) :=
  liftCLM (E := WeightedScalar 𝕜 (prodWeight u v))
    (fun p => single (E := WeightedScalar 𝕜 u) p.1 (c p.2)) 1 (evalSnd_bound u v c hc)

/-- Atom computation of `evalSnd`: `e_(m,n) ↦ c n e_m`. -/
theorem evalSnd_single (c : N → 𝕜) (hc : ∀ n, ‖c n‖ ≤ v n) (m : M) (n : N) :
    evalSnd u v c hc (single (m, n) 1) = single m (c n) :=
  (liftCLM_single _ _ _ (m, n) 1).trans (one_smul _ _)

end EvalSnd

end lpOneAlg

end RadiiPolynomial

end
