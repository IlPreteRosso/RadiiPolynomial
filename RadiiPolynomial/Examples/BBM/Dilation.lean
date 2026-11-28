import RadiiPolynomial.Examples.BBM.TaylorSource
import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.AffineProduct
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-!
# One Taylor certificate gives a family of Chebyshev zeros of the BBM member

The certified Taylor zero `xT` of `Examples/BBM/TaylorSource` (`ν = 11/10`, `ρ = 1`, final time
`1/5`, radius `1/4`) is transported by the affine substitution on the product carrier
`CrossGeometry.affineSubstProd` (second index `e₁ ↦ β (T₀ + T₁)`) into the Chebyshev carrier
`l1Product ℂ (k ↦ ν^|k|) (k ↦ μ^|k|)`, for every `μ ≥ 1` and real `β > 0` with
`β (1 + μ) ≤ 1`.

Contents (namespace `RadiiPolynomial.BBMDilation`):

* `adm_rhoT`: the admissibility `‖β‖ (1 + μ) ≤ ρ` at `ρ = 1` from `0 ≤ β`, `β (1 + μ) ≤ 1`.
* `xDil μ hβ hadm = affineSubstProd _ (adm_rhoT …) xT`, the transported zero.
* `dilation_zero`: `xDil` is fixed by the reflection `k ↦ -k` of the second index
  (`CrossGeometry.autSnd_affineSubstProd`), lies in the closed ball of radius `1/4` about
  `embFst gB`, and is a zero of `BBM.residual (BBM.chebOp _ μ (2β/5)) (embFst gB)`. Route: the
  zero transport `BBM.map_mem_closedBall_residual_eq_zero` at `Φ = affineSubstProd`
  (contraction `lpOneAlg.norm_mapSnd_apply_le`, centre `lpOneAlg.mapSnd_embFst`), with the
  operator square `CrossGeometry.smul_tensorOp_chebPrimitive_comp_affineSubstProd` at the first
  factor `BBM.symbolOp`, the times `t_T = 1/5`, `t_C = 2β/5`.
* `dilation_curve`: `2β/5 ≤ 1/5`, and for `t ∈ [0, 2β/5]` the Chebyshev slice of `xDil` at
  `2t/(2β/5) - 1` is the source curve `UT t` (`CrossGeometry.chebSlice_comp_affineSubstProd`).

These statements claim neither uniqueness of the transported zero nor a certificate at the new
data `(μ, β)`.

Terminal module: no library module imports it.
-/

noncomputable section

namespace RadiiPolynomial

namespace BBMDilation

open Metric Set

/-- Admissibility at `ρ = rhoT = 1`: `‖β‖ (1 + μ) ≤ 1` from `0 ≤ β` and `β (1 + μ) ≤ 1`. -/
theorem adm_rhoT (μ : PosReal) {β : ℝ} (hβ : 0 ≤ β) (hadm : β * (1 + (μ : ℝ)) ≤ 1) :
    ‖(β : ℂ)‖ * (1 + (μ : ℝ)) ≤ (rhoT : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
  exact hadm

/-- The transported zero `xDil = affineSubstProd _ (adm_rhoT μ hβ hadm) xT` in the Chebyshev
carrier with weights `ν^|k|` (`ν = nuB`) and `μ^|k|`. -/
def xDil (μ : PosReal) [Fact (1 ≤ (μ : ℝ))] {β : ℝ} (hβ : 0 ≤ β)
    (hadm : β * (1 + (μ : ℝ)) ≤ 1) :
    l1Product ℂ (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun k : ℤ => (μ : ℝ) ^ k.natAbs) :=
  CrossGeometry.affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (adm_rhoT μ hβ hadm) xT

/-- **The transported zero.** For every `μ ≥ 1` and real `β > 0` with `β (1 + μ) ≤ 1`, `xDil` is
fixed by the reflection of the second index, lies in `closedBall (embFst gB) (1/4)` and is a zero
of `BBM.residual (BBM.chebOp _ μ (2β/5)) (embFst gB)`. -/
theorem dilation_zero (μ : PosReal) [Fact (1 ≤ (μ : ℝ))] {β : ℝ} (hβ : 0 < β)
    (hadm : β * (1 + (μ : ℝ)) ≤ 1) :
    lpOneAlg.autSnd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun k : ℤ => (μ : ℝ) ^ k.natAbs)
        (AddEquiv.neg ℤ) (fun k => geomFiberZ_weight_neg μ k) (xDil μ hβ.le hadm)
        = xDil μ hβ.le hadm
      ∧ xDil μ hβ.le hadm ∈ closedBall (lpOneAlg.embFst (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
          (fun k : ℤ => (μ : ℝ) ^ k.natAbs) gB) (1 / 4)
      ∧ BBM.residual (BBM.chebOp (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) μ (2 * β / 5))
          (lpOneAlg.embFst (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun k : ℤ => (μ : ℝ) ^ k.natAbs) gB)
          (xDil μ hβ.le hadm) = 0 := by
  have hK : (BBM.chebOp (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) μ (2 * β / 5)).comp
      (CrossGeometry.affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
        (adm_rhoT μ hβ.le hadm)).toContinuousLinearMap
      = (CrossGeometry.affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
          (adm_rhoT μ hβ.le hadm)).toContinuousLinearMap.comp KT :=
    CrossGeometry.smul_tensorOp_chebPrimitive_comp_affineSubstProd _ (adm_rhoT μ hβ.le hadm)
      (BBM.symbolOp _) (t_T := 1 / 5) (t_C := 2 * β / 5) (by push_cast; ring)
  have hb : CrossGeometry.affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
        (adm_rhoT μ hβ.le hadm) bT
      = lpOneAlg.embFst (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (fun k : ℤ => (μ : ℝ) ^ k.natAbs) gB :=
    lpOneAlg.mapSnd_embFst _ _ _ _
  have h := BBM.map_mem_closedBall_residual_eq_zero (K := KT)
    (K' := BBM.chebOp (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) μ (2 * β / 5))
    (CrossGeometry.affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) (adm_rhoT μ hβ.le hadm))
    (fun x => lpOneAlg.norm_mapSnd_apply_le _ _ _ x) (fun x => DFunLike.congr_fun hK x)
    xT_mem residual_xT
  exact ⟨CrossGeometry.autSnd_affineSubstProd _ _ _, hb ▸ h⟩

/-- **The curve of the transported zero.** `2β/5 ≤ 1/5`, and for every `t ∈ [0, 2β/5]` the
Chebyshev slice of `xDil` at `2t/(2β/5) - 1` is the source curve `UT t`. -/
theorem dilation_curve (μ : PosReal) [Fact (1 ≤ (μ : ℝ))] {β : ℝ} (hβ : 0 < β)
    (hadm : β * (1 + (μ : ℝ)) ≤ 1) :
    2 * β / 5 ≤ 1 / 5
      ∧ ∀ t ∈ Icc (0 : ℝ) (2 * β / 5),
        lpOneAlg.chebSlice (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) μ (2 * t / (2 * β / 5) - 1)
          (xDil μ hβ.le hadm) = UT t := by
  have hμ : (1 : ℝ) ≤ μ := Fact.out
  refine ⟨by nlinarith, fun t ht => ?_⟩
  have htb : (0 : ℝ) < 2 * β / 5 := by positivity
  have hs : 2 * t / (2 * β / 5) - 1 ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ 2 * t / (2 * β / 5) := div_nonneg (by linarith [ht.1]) htb.le
      linarith
    · have : 2 * t / (2 * β / 5) ≤ 2 := by
        rw [div_le_iff₀ htb]
        linarith [ht.2]
      linarith
  have he := DFunLike.congr_fun
    (CrossGeometry.chebSlice_comp_affineSubstProd (fun k : ℤ => (nuB : ℝ) ^ k.natAbs)
      (adm_rhoT μ hβ.le hadm) hs) xT
  refine he.trans ?_
  show lpOneAlg.geomSlice (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT _ xT
    = lpOneAlg.geomSlice (fun k : ℤ => (nuB : ℝ) ^ k.natAbs) rhoT (t / (1 / 5)) xT
  congr 2
  field_simp
  ring

end BBMDilation

end RadiiPolynomial

end
