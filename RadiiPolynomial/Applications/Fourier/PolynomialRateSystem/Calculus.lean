import RadiiPolynomial.Algebra.Polynomial.CompPoly.Bounds
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Polynomial

/-!
# Scalar-rate calculus after arbitrary bounded columns

Each polynomial is evaluated once in the convolution algebra and transported back to the
physical carrier. The columns are already bounded operators; they need not come from a
constant raw output matrix. Input dimension L and number of rates J may both be zero.
The finite-exponent premise is inherited from the existing ConvolutionAlgebra service.
-/

open scoped ENNReal NNReal
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge

noncomputable section
namespace RadiiPolynomial.Fourier.PolynomialRateSystem

section Calculus
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)]
  {L J : ℕ}

local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X
local notation "R" => ConvolutionAlgebra E p h

/-- One scalar polynomial rate in physical coordinates, including the case L = 0. -/
def scalarRate (P : CompPoly L) (a : V) : X :=
  (ConvolutionAlgebra.toRing (p := p) h).symm (P.evalBanach (PolynomialFace.ringIn (p := p) h L a))

/-- The physical rate has the raw convolution-polynomial coefficient family. -/
theorem coeff_scalarRate (P : CompPoly L) (a : V) :
    coeff (scalarRate h P a) = PolynomialFace.rawEval P (fun j => coeff (a j)) := by
  change ConvolutionAlgebra.coeff (P.evalBanach (PolynomialFace.ringIn (p := p) h L a)) = _
  simpa only [PolynomialFace.ringIn_apply, ConvolutionAlgebra.coeff_toRing] using
    PolynomialFace.coeff_evalBanach h P (PolynomialFace.ringIn (p := p) h L a)

/-- The physical scalar derivative is the transported gradient row. -/
def DscalarRate (P : CompPoly L) (a : V) : V →L[ℝ] X :=
  (ConvolutionAlgebra.toRing (p := p) h).symm.toContinuousLinearMap.restrictScalars ℝ ∘L
    CompPoly.gradCLM P (PolynomialFace.ringIn (p := p) h L a) ∘L PolynomialFace.ringIn (p := p) h L

/-- The scalar derivative acts by the evaluated partials on the transported direction. -/
theorem DscalarRate_apply (P : CompPoly L) (a v : V) :
    DscalarRate (p := p) h P a v = (ConvolutionAlgebra.toRing (p := p) h).symm
      (∑ i, (P.pderiv i).evalBanach (PolynomialFace.ringIn (p := p) h L a) *
        ConvolutionAlgebra.toRing (p := p) h (v i)) := by
  simp [DscalarRate, CompPoly.gradCLM_apply, PolynomialFace.ringIn_apply]

/-- Derivative specification for direct scalar-rate evaluation; no selected input row is needed. -/
theorem hasFDerivAt_scalarRate (P : CompPoly L) (a : V) :
    HasFDerivAt (scalarRate h P) (DscalarRate (p := p) h P a) a := by
  let toX := (ConvolutionAlgebra.toRing (p := p) h).symm.toContinuousLinearMap.restrictScalars ℝ
  exact toX.hasFDerivAt.comp a
    ((CompPoly.hasFDerivAt_evalBanach P (PolynomialFace.ringIn (p := p) h L a)).comp a
      (PolynomialFace.ringIn (p := p) h L).hasFDerivAt)

/-- A scalar directional majorant is nonnegative even when the input dimension is zero. -/
theorem scalar_majorant_nonneg (P : CompPoly L) (hK : 0 ≤ K) {u : ℝ}
    (hu : 0 ≤ u) {β δ : Fin L → ℝ} {N : ℝ}
    (hN : P.lipschitzBoundK K u (β + δ) - P.lipschitzBoundK K u β ≤ N)
    (hβ : ∀ i, 0 ≤ β i) (hδ : ∀ i, 0 ≤ δ i) : 0 ≤ N := by
  refine (sub_nonneg.mpr ?_).trans hN
  rw [CompPoly.lipschitzBoundK_scale, CompPoly.lipschitzBoundK_scale]
  exact CompPoly.lipschitzBoundU_mono P
    (mul_nonneg hK hu)
    (fun i => mul_nonneg hK (hβ i))
    (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hδ i)) hK)

/-- The physical derivative variation of a scalar rate is bounded by its own majorant. -/
theorem norm_DscalarRate_sub_le (P : CompPoly L) {a b : V} {β δ : Fin L → ℝ} {N : ℝ}
    (hN : P.lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      P.lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖b i‖ ≤ β i) (hab : ∀ i, ‖a i - b i‖ ≤ δ i) :
    ‖DscalarRate (p := p) h P a - DscalarRate (p := p) h P b‖ ≤ N := by
  have hK : 0 < K := h.pos (FiberTrivialization.weight_ne_zero 0)
  have hN0 : 0 ≤ N := scalar_majorant_nonneg P hK.le (FiberTrivialization.weight_nonneg 0) hN
    (fun i => (norm_nonneg _).trans (hb i)) (fun i => (norm_nonneg _).trans (hab i))
  have hu : ‖(1 : R)‖ ≤ K * FiberTrivialization.weight (E := E) 0 :=
    ConvolutionAlgebra.norm_one.le
  have hb' : ∀ i, ‖PolynomialFace.ringIn (p := p) h L b i‖ ≤ (K • β) i := fun i => by
    rw [PolynomialFace.ringIn_apply, ConvolutionAlgebra.norm_toRing, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb i) hK.le
  have hab' : ∀ i,
      ‖PolynomialFace.ringIn (p := p) h L a i - PolynomialFace.ringIn (p := p) h L b i‖ ≤
        (K • δ) i := fun i => by
    rw [PolynomialFace.ringIn_apply, PolynomialFace.ringIn_apply, ← map_sub,
      ConvolutionAlgebra.norm_toRing, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hab i) hK.le
  have hN' : P.lipschitzBoundU (K * FiberTrivialization.weight (E := E) 0)
      (K • β + K • δ) - P.lipschitzBoundU (K * FiberTrivialization.weight (E := E) 0)
      (K • β) ≤ N := by
    rw [← smul_add, ← CompPoly.lipschitzBoundK_scale, ← CompPoly.lipschitzBoundK_scale]
    exact hN
  apply ContinuousLinearMap.opNorm_le_bound _ hN0
  intro v
  let s : R := ∑ i, ((P.pderiv i).evalBanach (PolynomialFace.ringIn (p := p) h L a) -
      (P.pderiv i).evalBanach (PolynomialFace.ringIn (p := p) h L b)) *
        ConvolutionAlgebra.toRing (p := p) h (v i)
  have hd : (DscalarRate (p := p) h P a - DscalarRate (p := p) h P b) v =
      (ConvolutionAlgebra.toRing (p := p) h).symm s := by
    rw [sub_apply, DscalarRate_apply, DscalarRate_apply, ← map_sub]
    congr 1
    simp only [s, sub_mul, Finset.sum_sub_distrib]
  have hs := CompPoly.norm_sum_pderiv_sub_mul_le_lipschitzBoundU_centred P
    (PolynomialFace.ringIn (p := p) h L a) (PolynomialFace.ringIn (p := p) h L b) (K • β) (K • δ)
    hu hb' hab' (PolynomialFace.ringIn (p := p) h L v)
  have hdir : ‖PolynomialFace.ringIn (p := p) h L v‖ ≤ K * ‖v‖ :=
    ((PolynomialFace.ringIn (p := p) h L).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (PolynomialFace.norm_ringIn_le (p := p) h L) (norm_nonneg v))
  have hscale : ‖s‖ = K * ‖(ConvolutionAlgebra.toRing (p := p) h).symm s‖ := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      ConvolutionAlgebra.norm_toRing (h := h) ((ConvolutionAlgebra.toRing (p := p) h).symm s)
  rw [hd]
  apply (mul_le_mul_iff_right₀ hK).mp
  calc
    _ = ‖s‖ := hscale.symm
    _ ≤ N * ‖PolynomialFace.ringIn (p := p) h L v‖ :=
      hs.trans (mul_le_mul_of_nonneg_right hN' (norm_nonneg _))
    _ ≤ N * (K * ‖v‖) := mul_le_mul_of_nonneg_left hdir hN0
    _ = _ := by ring

/-- The map with independent scalar rates and arbitrary already bounded preconditioned columns. -/
def mapRates (lin : V →L[𝕜] V) (cols : Fin J → X →L[𝕜] V)
    (rates : Fin J → CompPoly L) (force a : V) : V :=
  lin a - ∑ t, cols t (scalarRate h (rates t) a) - force

/-- The real derivative of mapRates, retaining each entire column before taking a norm. -/
def DmapRates (lin : V →L[𝕜] V) (cols : Fin J → X →L[𝕜] V)
    (rates : Fin J → CompPoly L) (a : V) : V →L[ℝ] V :=
  lin.restrictScalars ℝ - ∑ t, (cols t).restrictScalars ℝ ∘L DscalarRate (p := p) h (rates t) a

/-- Derivative specification for the preconditioned rate map. -/
theorem hasFDerivAt_mapRates (lin : V →L[𝕜] V) (cols : Fin J → X →L[𝕜] V)
    (rates : Fin J → CompPoly L) (force a : V) :
    HasFDerivAt (mapRates h lin cols rates force) (DmapRates h lin cols rates a) a := by
  change HasFDerivAt (fun x : V => lin x - ∑ t, cols t (scalarRate h (rates t) x) - force) _ a
  simpa only [DmapRates, Pi.sub_apply, Finset.sum_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars'] using
    ((lin.restrictScalars ℝ).hasFDerivAt.sub (HasFDerivAt.sum (u := Finset.univ) fun t _ =>
      ((cols t).restrictScalars ℝ).hasFDerivAt.comp a
        (hasFDerivAt_scalarRate h (rates t) a))).sub_const force

/-- Rowwise derivative variation. Nonnegativity of B is explicit because for L=0 the row
premise is vacuous, while the operator norm is still zero. No nonempty-dimension premise is used. -/
theorem norm_DmapRates_sub_le (lin : V →L[𝕜] V) (cols : Fin J → X →L[𝕜] V)
    (rates : Fin J → CompPoly L) {a b : V} {β δ : Fin L → ℝ}
    {N : Fin J → ℝ} {B : ℝ}
    (hN : ∀ t, (rates t).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      (rates t).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N t)
    (hb : ∀ i, ‖b i‖ ≤ β i) (hab : ∀ i, ‖a i - b i‖ ≤ δ i)
    (hB0 : 0 ≤ B)
    (hrow : ∀ i, (∑ t, ‖(ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L cols t‖ * N t) ≤ B) :
    ‖DmapRates h lin cols rates a - DmapRates h lin cols rates b‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB0
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg v))).2
  intro i
  have hi : ‖(ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L
      (DmapRates h lin cols rates a - DmapRates h lin cols rates b)‖ ≤ B := by
    have hsum (D : Fin J → V →L[ℝ] V) :
        (ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L (∑ t, D t) =
          ∑ t, (ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L D t := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    rw [DmapRates, DmapRates, sub_sub_sub_cancel_left, ContinuousLinearMap.comp_sub,
      norm_sub_rev, hsum, hsum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans (hrow i))
    have he : (ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L
        ((cols t).restrictScalars ℝ ∘L DscalarRate (p := p) h (rates t) a) -
        (ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L
        ((cols t).restrictScalars ℝ ∘L DscalarRate (p := p) h (rates t) b) =
        (((ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L cols t).restrictScalars ℝ) ∘L
          (DscalarRate (p := p) h (rates t) a - DscalarRate (p := p) h (rates t) b) := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      rfl
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact mul_le_mul_of_nonneg_left (norm_DscalarRate_sub_le h (rates t) (hN t) hb hab)
        (norm_nonneg _)
  exact (((ContinuousLinearMap.proj i : V →L[ℝ] X) ∘L
    (DmapRates h lin cols rates a - DmapRates h lin cols rates b)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg v))

end Calculus

end RadiiPolynomial.Fourier.PolynomialRateSystem
end
