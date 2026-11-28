import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ComplexEvaluation

/-!
# The Chebyshev time slice of the product carrier

For a type `M` with decidable equality, a positive weight `u` (no index structure) and
`1 ≤ μ`, the complex product carrier `l1Product ℂ u (k ↦ μ^|k|)` holds the series
`∑_(m,j) a_(m,j) T_|j|(s) e_m`, bilateral Chebyshev in the second index. Its slice at a time
`s` is the partial evaluation `∑_(m,j) a_(m,j) T_j(s) e_m` of the second index, an element of
`lpOneAlg M (WeightedScalar ℂ u)`. The time is projected onto `[-1, 1]` by Mathlib's
`Set.projIcc`, so the slice is defined at every real time and is the evaluation at `s` itself
for `s ∈ [-1, 1]`.

Contents (namespace `RadiiPolynomial.lpOneAlg`):

* `chebSlice u μ s : l1Product ℂ u (k ↦ μ^|k|) →L[ℂ] lpOneAlg M (WeightedScalar ℂ u)`, the
  partial evaluation `evalSnd` (`WeightedL1/ProductCarrier`) at the family `j ↦ T_j(σ)`, `σ` the
  projection of `s` onto `[-1, 1]` (weight bound from `norm_chebTComplex_le` and `1 ≤ μ`);
  atom laws `chebSlice_single` (`e_(m,j) ↦ T_j(σ) • e_m`, every real `s`) and
  `chebSlice_single_of_mem` (`e_(m,j) ↦ T_j(s) • e_m`, `s ∈ [-1, 1]`).
* Pure tensors (additive commutative monoid `M`, positive submultiplicative `u`, the classes of
  the factor embeddings), `s ∈ [-1, 1]`: `chebSlice_embFst_mul_embSnd`
  (`ι₁ b * ι₂ c ↦ chebEval μ c s • b`) and its atom case `chebSlice_embFst_single_mul_embSnd`
  (`ι₁ e_m * ι₂ c ↦ chebEval μ c s • e_m`), with the bilateral evaluation `chebEval` of
  `Chebyshev/ComplexEvaluation`.

Consumer: the slice law `chebSlice_comp_affineSubstProd` of `CrossGeometry/AffineProduct`.
-/

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

section ChebSlice

variable {M : Type*} [DecidableEq M] (u : M → ℝ) [PosWeight u]
variable (μ : PosReal) [Fact (1 ≤ (μ : ℝ))]

/-- **The Chebyshev time slice** at time `s`: the partial evaluation `evalSnd` of the second
index at the family `j ↦ T_j(σ)`, `σ` the projection of `s` onto `[-1, 1]`, i.e.
`e_(m,j) ↦ T_j(σ) e_m` (`1 ≤ μ`). -/
def chebSlice (s : ℝ) :
    l1Product ℂ u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) →L[ℂ] lpOneAlg M (WeightedScalar ℂ u) :=
  evalSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs)
    (fun j => chebTComplex j (Set.projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) s))
    (fun j => (norm_chebTComplex_le (Set.projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) s).2 j).trans
      (one_le_pow₀ Fact.out))

/-- Atom computation of `chebSlice` at every real time: `e_(m,j) ↦ T_j(σ) • e_m`, `σ` the
projection of `s` onto `[-1, 1]`. -/
theorem chebSlice_single (s : ℝ) (m : M) (j : ℤ) :
    chebSlice u μ s (single (m, j) 1)
      = chebTComplex j (Set.projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) s) • single m 1 :=
  (evalSnd_single _ _ _ _ m j).trans (single_smul (E := WeightedScalar ℂ u) m _)

/-- Atom computation of `chebSlice` for `s ∈ [-1, 1]`: `e_(m,j) ↦ T_j(s) • e_m`. -/
theorem chebSlice_single_of_mem {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (m : M) (j : ℤ) :
    chebSlice u μ s (single (m, j) 1) = chebTComplex j s • single m 1 := by
  rw [chebSlice_single, Set.projIcc_of_mem _ hs]

end ChebSlice

section ChebSliceTensor

variable {M : Type*} [AddCommMonoid M] [DecidableEq M] (u : M → ℝ) [SubMulWeightBase u]
variable (μ : PosReal) [Fact (1 ≤ (μ : ℝ))]

/-- **Pure tensors**, `s ∈ [-1, 1]`: `chebSlice (ι₁ b * ι₂ c) = chebEval μ c s • b`. -/
theorem chebSlice_embFst_mul_embSnd {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (b : lpOneAlg M (WeightedScalar ℂ u)) (c : lpOneAlg ℤ (geomFiberZ ℂ μ)) :
    chebSlice u μ s (embFst u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) b
        * embSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) c) = chebEval μ c s • b :=
  DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := (chebSlice u μ s).comp ((mulRightCLM (𝕜 := ℂ)
    (embSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) c)).comp
    (embFst (𝕜 := ℂ) u (fun k : ℤ => (μ : ℝ) ^ k.natAbs)).toContinuousLinearMap))
    (ψ₂ := chebEval μ c s • ContinuousLinearMap.id ℂ (lpOneAlg M (WeightedScalar ℂ u))) fun m => by
      have h := DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := (chebSlice u μ s).comp
        ((mulLeftCLM (𝕜 := ℂ) (embFst u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (single m 1))).comp
        (embSnd (𝕜 := ℂ) u (fun k : ℤ => (μ : ℝ) ^ k.natAbs)).toContinuousLinearMap))
        (ψ₂ := (chebEvalAtCLM μ hs).smulRight (single m 1 : lpOneAlg M (WeightedScalar ℂ u)))
        fun n => by
          show chebSlice u μ s (embFst u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (single m 1)
              * embSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (single n 1))
            = chebEvalAtCLM μ hs (single n 1) • single m 1
          rw [embFst_single_mul_embSnd_single, chebSlice_single_of_mem u μ hs, chebEvalAtCLM_apply,
            chebEval_single]) c
      rwa [ContinuousLinearMap.smulRight_apply, chebEvalAtCLM_apply] at h) b

/-- Pure tensors with an atom in the first factor, `s ∈ [-1, 1]`:
`chebSlice (ι₁ e_m * ι₂ c) = chebEval μ c s • e_m`. -/
theorem chebSlice_embFst_single_mul_embSnd {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (m : M)
    (c : lpOneAlg ℤ (geomFiberZ ℂ μ)) :
    chebSlice u μ s (embFst u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (single m 1)
        * embSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) c)
      = chebEval μ c s • single m 1 :=
  chebSlice_embFst_mul_embSnd u μ hs (single m 1) c

end ChebSliceTensor

end lpOneAlg

end RadiiPolynomial
