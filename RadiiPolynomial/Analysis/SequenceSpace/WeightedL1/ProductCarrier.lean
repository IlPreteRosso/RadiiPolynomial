import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances

/-!
# Weighted ℓ¹ on a product index

The carrier `l1Product 𝕜 u v` consists of coefficients on `M × N` with weight
`prodWeight u v (m, n) = u m * v n`, for positive weights `u` and `v`.

For additive commutative monoids and submultiplicative weights, `lpOneAlg.embFst`
and `lpOneAlg.embSnd` embed the factors as continuous algebra homomorphisms.
Their product has coefficients `(m, n) ↦ b_m * c_n` and norm `‖b‖ * ‖c‖`.
The map `lpOneAlg.autSnd` lifts a weight-preserving additive automorphism of the second
index. The continuous linear map `lpOneAlg.evalSnd` sends `e_(m,n)` to `c n • e_m`
for a weight-bounded family `c` on the second index.
-/

noncomputable section

namespace RadiiPolynomial

/-- The product carrier `ℓ¹_{u ⊗ v}(M × N; 𝕜)`: the weighted ℓ¹ algebra on `M × N` with the
product weight `(m, n) ↦ u m * v n`. -/
abbrev l1Product (𝕜 : Type*) [NormedField 𝕜] {M N : Type*} (u : M → ℝ) (v : N → ℝ)
    [PosWeight u] [PosWeight v] :=
  lpOneAlg (M × N) (WeightedScalar 𝕜 (prodWeight u v))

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
  let cP : l1Product 𝕜 u v →L[𝕜] 𝕜 := coeffCLM (m, n)
  let cM : lpOneAlg M (WeightedScalar 𝕜 u) →L[𝕜] 𝕜 := coeffCLM m
  let cN : lpOneAlg N (WeightedScalar 𝕜 v) →L[𝕜] 𝕜 := coeffCLM n
  have hb n' : cP (embFst u v b * embSnd u v (single n' 1))
      = toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n * toRealSeq b m :=
    DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := cP.comp ((mulRightCLM
      (embSnd u v (single n' 1))).comp (embFst (𝕜 := 𝕜) u v).toContinuousLinearMap))
      (ψ₂ := toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n • cM) fun m' => by
        show toRealSeq (embFst (𝕜 := 𝕜) u v (single m' 1) * embSnd u v (single n' 1)) (m, n)
          = toRealSeq (E := WeightedScalar 𝕜 v) (single n' (1 : 𝕜)) n
            * toRealSeq (E := WeightedScalar 𝕜 u) (single m' (1 : 𝕜)) m
        rw [embFst_single_mul_embSnd_single, toRealSeq_single, toRealSeq_single,
          toRealSeq_single]
        by_cases hm : m = m' <;> by_cases hn : n = n' <;> simp [hm, hn]) b
  exact DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := cP.comp ((mulLeftCLM (embFst u v b)).comp
    (embSnd (𝕜 := 𝕜) u v).toContinuousLinearMap)) (ψ₂ := toRealSeq b m • cN)
    fun n' => (hb n').trans (mul_comm _ _)) c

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
      = embSnd u v (autMap τ (WeightedScalar.weight_map_le_of_eq hτ) c) := by
  rw [← ContinuousAlgHom.comp_apply, autSnd_comp_embSnd, ContinuousAlgHom.comp_apply]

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
