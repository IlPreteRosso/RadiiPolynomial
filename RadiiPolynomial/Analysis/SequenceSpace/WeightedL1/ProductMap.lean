import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-!
# The product extension of a factor map in the second index

Data: a first index `M` with weight `u`, a source second index `N` with weight `v` and a target
second index `P` with weight `w` (additive commutative monoids with decidable equality, positive
submultiplicative weights), a complete normed field `𝕜`, and a continuous algebra homomorphism
`φ : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] lpOneAlg P (WeightedScalar 𝕜 w)` with the contraction
bound `hφ : ∀ a, ‖φ a‖ ≤ ‖a‖`. No weight is normalized.

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `mapSndAtom u φ`: the atom family `(m, n) ↦ ι₁ e_m * ι₂ (φ e_n)` in `l1Product 𝕜 u w`, with its
  weight bound `norm_mapSndAtom_le` (constant `1`, from `hφ` and the pure-tensor norm), its unit
  law `mapSndAtom_zero` and its product law `mapSndAtom_add`.
* `mapSnd u φ hφ : l1Product 𝕜 u v →A[𝕜] l1Product 𝕜 u w`: the algebra lift of `mapSndAtom u φ`
  at constant `1`, with the atom computation `mapSnd_single`, the embedding faces
  `mapSnd_comp_embFst` (`mapSnd ∘ ι₁ = ι₁`), `mapSnd_comp_embSnd` (`mapSnd ∘ ι₂ = ι₂ ∘ φ`), their
  pointwise forms `mapSnd_embFst`, `mapSnd_embSnd`, the pure-tensor face
  `mapSnd_embFst_mul_embSnd`, and the contraction bound `norm_mapSnd_apply_le`.
* `comp_mapSnd_eq_of_eval`: two first-factor-valued maps `E_tgt`, `E_src` with the pure-tensor
  forms `E_tgt (ι₁ e_m * ι₂ c) = χ_tgt c • e_m`, `E_src e_(m,n) = χ_src n • e_m` and the
  compatibility `χ_tgt (φ e_n) = χ_src n` satisfy `E_tgt ∘ mapSnd = E_src`.
* `autSnd_mapSnd`: if `autMap τ _` fixes every `φ e_n`, then `autSnd u w τ hτ` fixes the range
  of `mapSnd`.

Consumers: `WeightedL1/ProductOperator` (the operator squares of `mapSnd`) and
`CrossGeometry/AffineProduct` (the product extension `affineSubstProd` and its faces).
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

section ProductMap

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [DecidableEq M] [DecidableEq N] [DecidableEq P]
  (u : M → ℝ) {v : N → ℝ} {w : P → ℝ} [SubMulWeightBase u] [SubMulWeightBase v]
  [SubMulWeightBase w]

/-- The atom family `(m, n) ↦ ι₁ e_m * ι₂ (φ e_n)` of a factor map
`φ : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] lpOneAlg P (WeightedScalar 𝕜 w)`. -/
def mapSndAtom (φ : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] lpOneAlg P (WeightedScalar 𝕜 w))
    (p : M × N) : l1Product 𝕜 u w :=
  embFst (𝕜 := 𝕜) u w (single p.1 1) * embSnd u w (φ (single p.2 1))

variable (φ : lpOneAlg N (WeightedScalar 𝕜 v) →A[𝕜] lpOneAlg P (WeightedScalar 𝕜 w))

/-- Weight bound of the atoms at constant `1`: if `‖φ a‖ ≤ ‖a‖` for every `a`, then
`‖mapSndAtom u φ (m, n)‖ ≤ 1 * (u m * v n)`. -/
theorem norm_mapSndAtom_le (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : M × N) :
    ‖mapSndAtom u φ p‖
      ≤ 1 * FiberTrivialization.weight (E := WeightedScalar 𝕜 (prodWeight u v)) p := by
  have h2 := hφ (single p.2 1)
  rw [norm_single, norm_one, one_mul, WeightedScalar.fiberTrivialization_weight] at h2
  rw [mapSndAtom, norm_embFst_mul_embSnd, norm_single]
  simp only [norm_one, one_mul, WeightedScalar.fiberTrivialization_weight]
  exact mul_le_mul_of_nonneg_left h2 (PosWeight.weight_nonneg (w := u) _)

/-- Unit law of the atoms: `mapSndAtom u φ 0 = 1`. -/
theorem mapSndAtom_zero : mapSndAtom u φ 0 = 1 := by
  rw [mapSndAtom, Prod.fst_zero, Prod.snd_zero, continuousAlgHom_single_zero φ,
    continuousAlgHom_single_zero (embFst (𝕜 := 𝕜) u w), map_one, mul_one]

/-- Product law of the atoms: `mapSndAtom u φ (p + q) = mapSndAtom u φ p * mapSndAtom u φ q`. -/
theorem mapSndAtom_add (p q : M × N) :
    mapSndAtom u φ (p + q) = mapSndAtom u φ p * mapSndAtom u φ q := by
  rw [mapSndAtom, mapSndAtom, mapSndAtom, Prod.fst_add, Prod.snd_add,
    continuousAlgHom_single_add (embFst (𝕜 := 𝕜) u w),
    continuousAlgHom_single_add φ, map_mul, mul_mul_mul_comm]

variable (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)

/-- **The product extension of `φ` in the second index**
`mapSnd u φ hφ : l1Product 𝕜 u v →A[𝕜] l1Product 𝕜 u w`: the algebra lift of the atoms
`e_(m,n) ↦ ι₁ e_m * ι₂ (φ e_n)` at constant `1`, for a contraction `φ` (`hφ`). -/
def mapSnd : l1Product 𝕜 u v →A[𝕜] l1Product 𝕜 u w :=
  liftAlgHom (E := WeightedScalar 𝕜 (prodWeight u v)) (mapSndAtom u φ) 1
    (norm_mapSndAtom_le u φ hφ) (mapSndAtom_zero u φ) (mapSndAtom_add u φ)

/-- Atom computation: `mapSnd u φ hφ e_(m,n) = ι₁ e_m * ι₂ (φ e_n)`. -/
theorem mapSnd_single (m : M) (n : N) :
    mapSnd u φ hφ (single (m, n) 1)
      = embFst u w (single m 1) * embSnd u w (φ (single n 1)) :=
  liftAlgHom_single _ _ _ _ _ (m, n)

/-- First embedding face: `mapSnd ∘ ι₁ = ι₁`. -/
theorem mapSnd_comp_embFst : (mapSnd u φ hφ).comp (embFst u v) = embFst u w :=
  continuousAlgHom_ext fun m => by
    rw [ContinuousAlgHom.comp_apply, embFst_single, mapSnd_single,
      continuousAlgHom_single_zero φ, map_one, mul_one]

/-- Pointwise form of `mapSnd_comp_embFst`: `mapSnd (ι₁ b) = ι₁ b`. -/
theorem mapSnd_embFst (b : lpOneAlg M (WeightedScalar 𝕜 u)) :
    mapSnd u φ hφ (embFst u v b) = embFst u w b :=
  DFunLike.congr_fun (mapSnd_comp_embFst u φ hφ) b

/-- Second embedding face: `mapSnd ∘ ι₂ = ι₂ ∘ φ`. -/
theorem mapSnd_comp_embSnd : (mapSnd u φ hφ).comp (embSnd u v) = (embSnd u w).comp φ :=
  continuousAlgHom_ext fun n => by
    rw [ContinuousAlgHom.comp_apply, ContinuousAlgHom.comp_apply, embSnd_single, mapSnd_single,
      continuousAlgHom_single_zero (embFst (𝕜 := 𝕜) u w), one_mul]

/-- Pointwise form of `mapSnd_comp_embSnd`: `mapSnd (ι₂ c) = ι₂ (φ c)`. -/
theorem mapSnd_embSnd (c : lpOneAlg N (WeightedScalar 𝕜 v)) :
    mapSnd u φ hφ (embSnd u v c) = embSnd u w (φ c) :=
  DFunLike.congr_fun (mapSnd_comp_embSnd u φ hφ) c

/-- Pure tensors: `mapSnd (ι₁ b * ι₂ c) = ι₁ b * ι₂ (φ c)`. -/
theorem mapSnd_embFst_mul_embSnd (b : lpOneAlg M (WeightedScalar 𝕜 u))
    (c : lpOneAlg N (WeightedScalar 𝕜 v)) :
    mapSnd u φ hφ (embFst u v b * embSnd u v c) = embFst u w b * embSnd u w (φ c) := by
  rw [map_mul, mapSnd_embFst, mapSnd_embSnd]

/-- Contraction bound: `‖mapSnd u φ hφ a‖ ≤ ‖a‖`. -/
theorem norm_mapSnd_apply_le (a : l1Product 𝕜 u v) : ‖mapSnd u φ hφ a‖ ≤ ‖a‖ :=
  (norm_liftAlgHom_apply_le _ _ _ _ _ a).trans_eq (one_mul _)

/-- **Evaluation face**: if `E_tgt (ι₁ e_m * ι₂ c) = χ_tgt c • e_m`,
`E_src e_(m,n) = χ_src n • e_m` and `χ_tgt (φ e_n) = χ_src n`, then
`E_tgt ∘ mapSnd = E_src` as continuous linear maps. -/
theorem comp_mapSnd_eq_of_eval
    {E_tgt : l1Product 𝕜 u w →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u)}
    {E_src : l1Product 𝕜 u v →L[𝕜] lpOneAlg M (WeightedScalar 𝕜 u)}
    {χ_tgt : lpOneAlg P (WeightedScalar 𝕜 w) → 𝕜} {χ_src : N → 𝕜}
    (hTgt : ∀ m c, E_tgt (embFst u w (single m 1) * embSnd u w c) = χ_tgt c • single m 1)
    (hSrc : ∀ m n, E_src (single (m, n) 1) = χ_src n • single m 1)
    (hcompat : ∀ n, χ_tgt (φ (single n 1)) = χ_src n) :
    E_tgt.comp (mapSnd u φ hφ).toContinuousLinearMap = E_src :=
  continuousLinearMap_ext fun p => by
    obtain ⟨m, n⟩ := p
    show E_tgt (mapSnd u φ hφ (single (m, n) 1)) = E_src (single (m, n) 1)
    rw [mapSnd_single, hTgt, hSrc, hcompat]

/-- **Range under the second-coordinate automorphism**: if `autMap τ _` fixes every atom image
`φ e_n`, then `autSnd u w τ hτ` fixes every value of `mapSnd`. -/
theorem autSnd_mapSnd (τ : P ≃+ P) (hτ : ∀ n, w (τ n) = w n)
    (hfix : ∀ n,
      autMap τ (WeightedScalar.weight_map_le_of_eq hτ) (φ (single n 1)) = φ (single n 1))
    (a : l1Product 𝕜 u v) : autSnd u w τ hτ (mapSnd u φ hφ a) = mapSnd u φ hφ a := by
  have hc : (autSnd (𝕜 := 𝕜) u w τ hτ).comp (mapSnd u φ hφ) = mapSnd u φ hφ :=
    continuousAlgHom_ext fun p => by
      obtain ⟨m, n⟩ := p
      rw [ContinuousAlgHom.comp_apply, mapSnd_single, map_mul, autSnd_embFst_apply,
        autSnd_embSnd, hfix]
  exact DFunLike.congr_fun hc a

end ProductMap

end lpOneAlg

end RadiiPolynomial

end
