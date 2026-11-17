import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductMap

/-!
# The operator acting in each factor of the product carrier

Data: a first index `M` with weight `u` and a second index `N` with weight `v` (additive
commutative monoids with decidable equality, positive submultiplicative weights) and a complete
nontrivially normed field `𝕜`; the operator norm of Mathlib is used for the lift constant. No
weight is normalized.

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `tensorCol_bound u v T₁ T₂`: the columns `(m, n) ↦ ι₁ (T₁ e_m) * ι₂ (T₂ e_n)` are bounded by
  `‖T₁‖ * ‖T₂‖` times the product weight (pure-tensor norm `norm_embFst_mul_embSnd` and
  `ContinuousLinearMap.le_opNorm`).
* `tensorOp u v T₁ T₂ : l1Product 𝕜 u v →L[𝕜] l1Product 𝕜 u v`: the linear lift (`liftCLM`, constant
  `‖T₁‖ * ‖T₂‖`) of these columns for bounded operators `T₁` on `lpOneAlg M (WeightedScalar 𝕜 u)`
  and `T₂` on `lpOneAlg N (WeightedScalar 𝕜 v)`, with the atom computation `tensorOp_single`, the
  pure-tensor rule `tensorOp_embFst_mul_embSnd` (`(T₁ ⊗ T₂)(ι₁ b * ι₂ c) = ι₁ (T₁ b) * ι₂ (T₂ c)`),
  the bounds `norm_tensorOp_apply_le` (`‖(T₁ ⊗ T₂) a‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖a‖`) and `norm_tensorOp_le`,
  and homogeneity in the second slot `tensorOp_smul_right`.
* Operator squares of the product extension `mapSnd` (`WeightedL1/ProductMap`) of a contraction
  `φ` between second-index algebras: from `J_tgt ∘ φ = c • (φ ∘ J_src)`,
  `tensorOp_comp_mapSnd` gives `(L ⊗ J_tgt) ∘ mapSnd = c • (mapSnd ∘ (L ⊗ J_src))` for every bounded
  first-factor operator `L`, and `smul_tensorOp_comp_mapSnd` gives
  `(t_C • (L ⊗ J_tgt)) ∘ mapSnd = mapSnd ∘ (t_T • (L ⊗ J_src))` under `t_C * c = t_T`.

Consumers: `CrossGeometry/AffineProduct` (the scaled operator square of `affineSubstProd`) and
the family operators `BBM.chebOp`, `BBM.taylorOp` of `Applications/BBM/Operators`.
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

section TensorOp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
variable (u : M → ℝ) (v : N → ℝ) [SubMulWeightBase u] [SubMulWeightBase v]

/-- Column bound: `‖ι₁ (T₁ e_m) * ι₂ (T₂ e_n)‖ ≤ ‖T₁‖ * ‖T₂‖ * (u m * v n)`. -/
theorem tensorCol_bound
    (T₁ : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    (T₂ : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] lpOneAlg N (WeightedScalar 𝕜 v)) (p : M × N) :
    ‖embFst u v (T₁ (single p.1 1)) * embSnd u v (T₂ (single p.2 1))‖
      ≤ (‖T₁‖ * ‖T₂‖) * FiberTrivialization.weight (E := WeightedScalar 𝕜 (prodWeight u v)) p := by
  rw [norm_embFst_mul_embSnd, WeightedScalar.fiberTrivialization_weight]
  have h1 := T₁.le_opNorm (single p.1 1)
  have h2 := T₂.le_opNorm (single p.2 1)
  rw [norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight] at h1 h2
  refine (mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg (w := u) _))).trans_eq ?_
  show _ = ‖T₁‖ * ‖T₂‖ * (u p.1 * v p.2)
  ring

/-- **The operator acting in each factor** `T₁ ⊗ T₂ : l1Product 𝕜 u v →L[𝕜] l1Product 𝕜 u v`:
the linear lift of the columns `e_(m,n) ↦ ι₁ (T₁ e_m) * ι₂ (T₂ e_n)` at constant
`‖T₁‖ * ‖T₂‖`. -/
def tensorOp (T₁ : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    (T₂ : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] lpOneAlg N (WeightedScalar 𝕜 v)) :
    l1Product 𝕜 u v →L[𝕜] l1Product 𝕜 u v :=
  liftCLM (E := WeightedScalar 𝕜 (prodWeight u v))
    (fun p => embFst u v (T₁ (single p.1 1)) * embSnd u v (T₂ (single p.2 1)))
    (‖T₁‖ * ‖T₂‖) (tensorCol_bound u v T₁ T₂)

variable (T₁ : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
  (T₂ : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] lpOneAlg N (WeightedScalar 𝕜 v))

/-- Atom computation: `(T₁ ⊗ T₂) e_(m,n) = ι₁ (T₁ e_m) * ι₂ (T₂ e_n)`. -/
theorem tensorOp_single (m : M) (n : N) :
    tensorOp u v T₁ T₂ (single (m, n) 1)
      = embFst u v (T₁ (single m 1)) * embSnd u v (T₂ (single n 1)) :=
  (liftCLM_single _ _ _ (m, n) 1).trans (one_smul _ _)

/-- Bound: `‖(T₁ ⊗ T₂) a‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖a‖`. -/
theorem norm_tensorOp_apply_le (a : l1Product 𝕜 u v) :
    ‖tensorOp u v T₁ T₂ a‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖a‖ :=
  norm_liftCLM_apply_le _ _ _ a

/-- Operator-norm bound: `‖T₁ ⊗ T₂‖ ≤ ‖T₁‖ * ‖T₂‖`. -/
theorem norm_tensorOp_le : ‖tensorOp u v T₁ T₂‖ ≤ ‖T₁‖ * ‖T₂‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_tensorOp_apply_le u v T₁ T₂)

/-- **Pure-tensor rule**: `(T₁ ⊗ T₂)(ι₁ b * ι₂ c) = ι₁ (T₁ b) * ι₂ (T₂ c)`. -/
theorem tensorOp_embFst_mul_embSnd (b : lpOneAlg M (WeightedScalar 𝕜 u))
    (c : lpOneAlg N (WeightedScalar 𝕜 v)) :
    tensorOp u v T₁ T₂ (embFst u v b * embSnd u v c) = embFst u v (T₁ b) * embSnd u v (T₂ c) := by
  have hb : ∀ n : N, tensorOp u v T₁ T₂ (embFst u v b * embSnd u v (single n 1))
      = embFst u v (T₁ b) * embSnd u v (T₂ (single n 1)) := by
    intro n
    have hL : (tensorOp u v T₁ T₂).comp
        ((mulRightCLM (𝕜 := 𝕜) (embSnd u v (single n 1))).comp
          (embFst (𝕜 := 𝕜) u v).toContinuousLinearMap)
        = (mulRightCLM (𝕜 := 𝕜) (embSnd u v (T₂ (single n 1)))).comp
          ((embFst (𝕜 := 𝕜) u v).toContinuousLinearMap.comp T₁) := by
      refine continuousLinearMap_ext fun m => ?_
      show tensorOp u v T₁ T₂ (embFst u v (single m 1) * embSnd u v (single n 1))
        = embFst u v (T₁ (single m 1)) * embSnd u v (T₂ (single n 1))
      rw [embFst_single_mul_embSnd_single, tensorOp_single]
    exact DFunLike.congr_fun hL b
  have hL : (tensorOp u v T₁ T₂).comp
      ((mulLeftCLM (𝕜 := 𝕜) (embFst u v b)).comp
        (embSnd (𝕜 := 𝕜) u v).toContinuousLinearMap)
      = (mulLeftCLM (𝕜 := 𝕜) (embFst u v (T₁ b))).comp
        ((embSnd (𝕜 := 𝕜) u v).toContinuousLinearMap.comp T₂) :=
    continuousLinearMap_ext fun n => hb n
  exact DFunLike.congr_fun hL c

/-- Homogeneity in the second slot: `T₁ ⊗ (r • T₂) = r • (T₁ ⊗ T₂)`. -/
theorem tensorOp_smul_right (r : 𝕜) : tensorOp u v T₁ (r • T₂) = r • tensorOp u v T₁ T₂ :=
  continuousLinearMap_ext fun p => by
    obtain ⟨m, n⟩ := p
    show tensorOp u v T₁ (r • T₂) (single (m, n) 1) = r • tensorOp u v T₁ T₂ (single (m, n) 1)
    rw [tensorOp_single, tensorOp_single]
    show _ * embSnd u v (r • T₂ (single n 1)) = _
    rw [map_smul, mul_smul_comm]

end TensorOp

section Square

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [DecidableEq M] [DecidableEq N] [DecidableEq P]
  (u : M → ℝ) {v : N → ℝ} {w : P → ℝ} [SubMulWeightBase u] [SubMulWeightBase v]
  [SubMulWeightBase w]
variable (φ : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] lpOneAlg P (WeightedScalar 𝕜 w))
  (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)

/-- **Operator square** of the product extension: for every bounded first-factor operator `L`,
if `J_tgt ∘ φ = c • (φ ∘ J_src)`, then `(L ⊗ J_tgt) ∘ mapSnd = c • (mapSnd ∘ (L ⊗ J_src))`. -/
theorem tensorOp_comp_mapSnd
    (L : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    {J_src : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] lpOneAlg N (WeightedScalar 𝕜 v)}
    {J_tgt : lpOneAlg P (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg P (WeightedScalar 𝕜 w)} {c : 𝕜}
    (hJ : J_tgt.comp φ.toContinuousLinearMap = c • (φ.toContinuousLinearMap.comp J_src)) :
    (tensorOp u w L J_tgt).comp (mapSnd u φ hφ).toContinuousLinearMap
      = c • ((mapSnd u φ hφ).toContinuousLinearMap.comp (tensorOp u v L J_src)) :=
  continuousLinearMap_ext fun p => by
    obtain ⟨m, n⟩ := p
    have hn : J_tgt (φ (single n 1)) = c • φ (J_src (single n 1)) :=
      DFunLike.congr_fun hJ _
    show tensorOp u w L J_tgt (mapSnd u φ hφ (single (m, n) 1))
      = c • mapSnd u φ hφ (tensorOp u v L J_src (single (m, n) 1))
    rw [mapSnd_single, tensorOp_embFst_mul_embSnd, hn, tensorOp_single,
      mapSnd_embFst_mul_embSnd, map_smul, mul_smul_comm]

/-- **Scaled operator square**: if `J_tgt ∘ φ = c • (φ ∘ J_src)` and `t_C * c = t_T`, then
`(t_C • (L ⊗ J_tgt)) ∘ mapSnd = mapSnd ∘ (t_T • (L ⊗ J_src))`. -/
theorem smul_tensorOp_comp_mapSnd
    (L : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u))
    {J_src : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] lpOneAlg N (WeightedScalar 𝕜 v)}
    {J_tgt : lpOneAlg P (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg P (WeightedScalar 𝕜 w)}
    {c t_C t_T : 𝕜}
    (hJ : J_tgt.comp φ.toContinuousLinearMap = c • (φ.toContinuousLinearMap.comp J_src))
    (hc : t_C * c = t_T) :
    (t_C • tensorOp u w L J_tgt).comp (mapSnd u φ hφ).toContinuousLinearMap
      = (mapSnd u φ hφ).toContinuousLinearMap.comp (t_T • tensorOp u v L J_src) := by
  rw [ContinuousLinearMap.smul_comp, tensorOp_comp_mapSnd u φ hφ L hJ, smul_smul, hc,
    ContinuousLinearMap.comp_smul]

end Square

end lpOneAlg

end RadiiPolynomial

end
