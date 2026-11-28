import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Affine
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductOperator
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.ProductSlice
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ProductSlice
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-!
# The affine substitutions on the product carrier

Complex scalars. The first index is an additive commutative monoid `M` with a positive
submultiplicative weight `u`, left untouched; the second index carries the affine substitution
`affineSubst h : lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ)`
(`CrossGeometry/Affine`, `e₁ ↦ β (T₀ + T₁)`, `h : ‖β‖ (1 + μ) ≤ ρ`, `1 ≤ μ`). Applying
`lpOneAlg.mapSnd` to this contraction leaves the first coordinate unchanged.

Contents (namespace `RadiiPolynomial.CrossGeometry`):

* `affineSubstProd u h : l1Product ℂ u (n ↦ ρ^n) →A[ℂ] l1Product ℂ u (k ↦ μ^|k|)`, the product
  extension `mapSnd u (affineSubst h) _` (contraction bound `norm_affineSubst_apply_le`), so
  `e_(m,n) ↦ ι₁ e_m * ι₂ (affineSubst h e_n)`.
* `autSnd_affineSubstProd`: the range is fixed by the reflection `k ↦ -k` of the second index,
  `autSnd` at `AddEquiv.neg ℤ` (`autSnd_mapSnd` with `refl_affineSubst`, through the bridge
  `lpOneAlg.autMap_neg_eq_refl`: on the second factor `autMap` at the negation is `refl`).
* `smul_tensorOp_chebPrimitive_comp_affineSubstProd`, the scaled operator square: for every
  bounded first-factor operator `L` and real times with `t_C = 2 β t_T`,
  `((t_C/2) • (L ⊗ chebPrimitive μ)) ∘ affineSubstProd = affineSubstProd ∘ (t_T • (L ⊗ geomPrimitive ρ))`,
  `β = 0` included. Derived from `lpOneAlg.smul_tensorOp_comp_mapSnd` at
  `J_tgt = β • chebPrimitive μ`, `c = 1`, which is the division-free primitive identity
  `smul_chebPrimitive_comp_affineSubst`.
* `chebSlice_comp_affineSubstProd`, the slice law: for real `b` with `|b| (1 + μ) ≤ ρ` and
  `s ∈ [-1, 1]`, `chebSlice u μ s ∘ affineSubstProd = geomSlice u ρ (b (1 + s))`: the Chebyshev
  slice after the product map is the Taylor slice at the affine time (`comp_mapSnd_eq_of_eval`
  with `chebEval_affineSubst_single`; the time `b (1 + s)` lies in `[-ρ, ρ]`).

Hypotheses. `[Fact (1 ≤ μ)]` (the bilateral algebra); the admissibility inequality
`‖β‖ (1 + μ) ≤ ρ` is a supplied hypothesis; no `ρ ≥ 1`, no normalization of `u`.

Consumed by `Examples/BBM/Dilation` (the transported zero and its curve).
-/

noncomputable section

namespace RadiiPolynomial

namespace CrossGeometry

open Set

section AffineProduct

variable {M : Type*} [AddCommMonoid M] [DecidableEq M] (u : M → ℝ) [SubMulWeightBase u]
variable {μ ρ : PosReal} [Fact (1 ≤ (μ : ℝ))] {β : ℂ}

/-- **The affine substitution on the product carrier**: the product extension `lpOneAlg.mapSnd`
of `affineSubst h` in the second index, `e_(m,n) ↦ ι₁ e_m * ι₂ (affineSubst h e_n)`, under
`h : ‖β‖ (1 + μ) ≤ ρ`. -/
def affineSubstProd (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) :
    l1Product ℂ u (fun n : ℕ => (ρ : ℝ) ^ n)
      →A[ℂ] l1Product ℂ u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) :=
  lpOneAlg.mapSnd u (affineSubst h) (norm_affineSubst_apply_le h)

variable (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ)

/-- **Reflection invariance of the range**: `autSnd` at the negation `AddEquiv.neg ℤ` of the
second index fixes every value of `affineSubstProd u h`. -/
theorem autSnd_affineSubstProd (a : l1Product ℂ u (fun n : ℕ => (ρ : ℝ) ^ n)) :
    lpOneAlg.autSnd u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (AddEquiv.neg ℤ)
        (fun k => geomFiberZ_weight_neg μ k) (affineSubstProd u h a)
      = affineSubstProd u h a :=
  lpOneAlg.autSnd_mapSnd u _ _ (AddEquiv.neg ℤ) _ (fun n => by
    rw [lpOneAlg.autMap_neg_eq_refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ), refl_affineSubst]) a

/-- **The scaled operator square**: for every bounded first-factor operator `L` and real times
with `t_C = 2 β t_T`,
`((t_C/2) • (L ⊗ chebPrimitive μ)) ∘ affineSubstProd = affineSubstProd ∘ (t_T • (L ⊗ geomPrimitive ρ))`;
`β = 0` included (then `t_C = 0`). -/
theorem smul_tensorOp_chebPrimitive_comp_affineSubstProd
    (L : lpOneAlg M (WeightedScalar ℂ u) →L[ℂ] lpOneAlg M (WeightedScalar ℂ u)) {t_T t_C : ℝ}
    (ht : ((t_C : ℝ) : ℂ) = 2 * β * t_T) :
    (((t_C / 2 : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) L
        (lpOneAlg.chebPrimitive μ)).comp (affineSubstProd u h).toContinuousLinearMap
      = (affineSubstProd u h).toContinuousLinearMap.comp
          (((t_T : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun n : ℕ => (ρ : ℝ) ^ n) L
            (lpOneAlg.geomPrimitive ρ)) := by
  have hJ : (β • lpOneAlg.chebPrimitive μ).comp (affineSubst h).toContinuousLinearMap
      = (1 : ℂ) • ((affineSubst h).toContinuousLinearMap.comp (lpOneAlg.geomPrimitive ρ)) := by
    rw [ContinuousLinearMap.smul_comp, one_smul, smul_chebPrimitive_comp_affineSubst]
  have hL : ((t_C / 2 : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) L
        (lpOneAlg.chebPrimitive μ)
      = ((t_T : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) L
        (β • lpOneAlg.chebPrimitive μ) := by
    rw [lpOneAlg.tensorOp_smul_right, smul_smul]
    congr 1
    push_cast
    rw [ht]
    ring
  rw [hL]
  exact lpOneAlg.smul_tensorOp_comp_mapSnd u _ _ L hJ (mul_one _)

/-- **The slice law**: for real `b` with `‖b‖ (1 + μ) ≤ ρ` and `s ∈ [-1, 1]`, the Chebyshev slice
at `s` after the product map is the Taylor slice at the affine time `b (1 + s)`:
`chebSlice u μ s ∘ affineSubstProd = geomSlice u ρ (b (1 + s))`. -/
theorem chebSlice_comp_affineSubstProd {b : ℝ} (hb : ‖(b : ℂ)‖ * (1 + (μ : ℝ)) ≤ ρ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (lpOneAlg.chebSlice u μ s).comp (affineSubstProd u hb).toContinuousLinearMap
      = lpOneAlg.geomSlice u ρ (b * (1 + s)) := by
  have hμ : (1 : ℝ) ≤ μ := Fact.out
  have hab : |b| * (1 + (μ : ℝ)) ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs] at hb
  have h1 : |b * (1 + s)| ≤ ρ := by
    rw [abs_mul, abs_of_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s)]
    nlinarith [abs_nonneg b, hs.2]
  have hmem : b * (1 + s) ∈ Icc (-(ρ : ℝ)) ρ := abs_le.mp h1
  refine lpOneAlg.comp_mapSnd_eq_of_eval u _ _ (χ_tgt := fun c => lpOneAlg.chebEval μ c s)
    (χ_src := fun n => (((b * (1 + s)) : ℝ) : ℂ) ^ n)
    (fun m c => lpOneAlg.chebSlice_embFst_mul_embSnd u μ hs _ c) (fun m n => ?_) (fun n => ?_)
  · rw [lpOneAlg.geomSlice_single, lpOneAlg.geomSliceFam, Set.projIcc_of_mem _ hmem]
    rfl
  · show lpOneAlg.chebEval μ (affineSubst hb (lpOneAlg.single n 1)) s = _
    rw [chebEval_affineSubst_single hb n hs]
    push_cast
    ring

end AffineProduct

end CrossGeometry

end RadiiPolynomial

end
