import RadiiPolynomial.Examples.Fourier.ComplexHeat.Mild
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.Schur
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The heat semigroup is a contractive diagonal on the bilateral sum space. The
Laplacian itself stays in the raw coefficient equation. The nonlinear term uses
the norm-one convolution of the unweighted Fourier algebra.
-/

noncomputable section
open scoped ENNReal unitInterval Topology
open Filter Set MeasureTheory Metric
open RadiiPolynomial.WeightedLp

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

def heatSymbol (k : ℤ) : ℝ := -((2 * Real.pi)^2 * (k : ℝ)^2)

def heatMultiplier (z : ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (z * heatSymbol k * (max 0 t : ℝ))

private theorem norm_heatMultiplier_le {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) (k : ℤ) :
    ‖heatMultiplier z t k‖ ≤ 1 := by
  rw [heatMultiplier, Complex.norm_exp, Real.exp_le_one_iff]
  have hSymbol : heatSymbol k ≤ 0 := neg_nonpos.2 (by positivity)
  have ht : 0 ≤ max (0 : ℝ) t := le_max_left _ _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz hSymbol) ht

private theorem heatMultiplier_bdd {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) :
    BddAbove (Set.range fun k : ℤ => ‖heatMultiplier z t k‖) :=
  ⟨1, fun _ ⟨k, hk⟩ => hk ▸ norm_heatMultiplier_le hz t k⟩

/-- The family is extended to negative times by the identity for use under interval integrals. -/
def heatSemigroup (z : ℂ) (hz : 0 ≤ z.re) (t : ℝ) : State →L[ℂ] State :=
  WeightedLp.diagCLM (heatMultiplier z t) (heatMultiplier_bdd hz t)

theorem coeff_heatSemigroup (z : ℂ) (hz : 0 ≤ z.re) (t : ℝ) (a : State) (k : ℤ) :
    coeff (heatSemigroup z hz t a) k = heatMultiplier z t k * coeff a k :=
  coeff_diagCLM _ _ _ _

theorem norm_heatSemigroup_le (z : ℂ) (hz : 0 ≤ z.re) (t : ℝ) :
    ‖heatSemigroup z hz t‖ ≤ 1 :=
  norm_diagCLM_le _ _ (norm_heatMultiplier_le hz t) zero_le_one

theorem heatSemigroup_at_zero (z : ℂ) (hz : 0 ≤ z.re) :
    heatSemigroup z hz 0 = ContinuousLinearMap.id ℂ State := by
  ext a : 1
  apply WeightedLp.ext_coeff
  funext k
  rw [coeff_heatSemigroup]
  simp [heatMultiplier]

theorem continuous_heatSemigroup_apply (z : ℂ) (hz : 0 ≤ z.re) (a : State) :
    Continuous (fun t : ℝ => heatSemigroup z hz t a) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simp_rw [state_norm_eq, coeff_sub, Pi.sub_apply, coeff_heatSemigroup]
  let f := fun t' (k : ℤ) =>
    ‖heatMultiplier z t' k * coeff a k - heatMultiplier z t k * coeff a k‖
  have hf (t' : ℝ) (k : ℤ) : ‖f t' k‖ ≤ 2 * ‖coeff a k‖ := by
    simp only [f, norm_norm]
    calc
      _ ≤ ‖heatMultiplier z t' k * coeff a k‖ + ‖heatMultiplier z t k * coeff a k‖ := norm_sub_le _ _
      _ ≤ 1 * ‖coeff a k‖ + 1 * ‖coeff a k‖ := by
        simp only [norm_mul]
        gcongr <;> exact norm_heatMultiplier_le hz _ _
      _ = _ := by ring
  have hc (k : ℤ) : Continuous (fun t' => f t' k) := by
    unfold f heatMultiplier
    fun_prop
  have h0 (k : ℤ) : f t k = 0 := by simp [f]
  simpa [f, h0, sub_self] using
    tendsto_tsum_of_dominated_convergence ((summable_coeff_norm a).mul_left 2)
      (f := f) (g := fun _ => 0) (fun k => (h0 k) ▸ (hc k).continuousAt.tendsto)
      (Eventually.of_forall hf)

theorem continuous_heatSemigroup (z : ℂ) (hz : 0 ≤ z.re) :
    Continuous (fun a : ℝ × State => heatSemigroup z hz a.1 a.2) := by
  apply continuous_iff_continuousAt.2
  intro a
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := Metric.continuousAt_iff.1
    (continuous_heatSemigroup_apply z hz a.2).continuousAt (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ (by positivity), fun b hb => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hb
  have ht' := ht (hb.1.trans_le (min_le_left _ _))
  have hx' := hb.2.trans_le (min_le_right δ (ε / 2))
  simp only [dist_eq_norm] at ht' hx' ⊢
  have hpath : ‖heatSemigroup z hz b.1 (b.2 - a.2)‖ ≤ ‖b.2 - a.2‖ := by
    refine ((heatSemigroup z hz b.1).le_opNorm _).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_heatSemigroup_le z hz b.1) (norm_nonneg (b.2 - a.2))
  calc
    _ = ‖heatSemigroup z hz b.1 (b.2 - a.2) +
          (heatSemigroup z hz b.1 a.2 - heatSemigroup z hz a.1 a.2)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ _ + _ := norm_add_le _ _
    _ < ε := by linarith

private theorem heatRowBound :
    WeightedLp.RowBound (FiberTrivialization.weight
      (E := WeightedScalar ℂ (fun _ : ℤ => (1 : ℝ)))) ∞ 1 := by
  apply WeightedLp.RowBound.top_of_le_mul
  · simp [WeightedScalar.fiberTrivialization_weight]
  · simp [WeightedScalar.fiberTrivialization_weight]

/-- Time normalization multiplies the convolution by the complex step increment. -/
def heatBilinear (z : ℂ) : State →L[ℂ] State →L[ℂ] State :=
  z • WeightedLp.convCLM heatRowBound

theorem norm_heatBilinear_apply_le (z : ℂ) (a b : State) :
    ‖heatBilinear z a b‖ ≤ ‖z‖ * ‖a‖ * ‖b‖ := by
  simp only [heatBilinear, smul_apply, norm_smul]
  calc
    _ ≤ ‖z‖ * (1 * ‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left (norm_convCLM_apply_le heatRowBound _ _) (norm_nonneg _)
    _ = _ := by ring

theorem coeff_heatBilinear (z : ℂ) (a b : State) (k : ℤ) :
    coeff (heatBilinear z a b) k = z * ∑' m : ℤ, coeff a (k - m) * coeff b m := by
  simp only [heatBilinear, smul_apply, coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_convCLM, RadiiPolynomial.DiscreteConvolution.addRingConvolution_apply_sub]
  congr 1
  rw [← (Equiv.subLeft k).tsum_eq]
  apply tsum_congr
  intro m
  simp

/-- Local existence in the requested trajectory ball for the actual normalized heat equation,
from a residual bound on the mild map and two scalar inequalities. -/
theorem exists_heatMildStep (z : ℂ) (hz : 0 ≤ z.re) (a : State) (p : Segment State)
    {P δ r : ℝ} (hP : ‖p‖ ≤ P)
    (hδ : ‖mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a p - p‖ ≤ δ)
    (hr : 0 ≤ r) (hself : δ + ‖z‖ * (2 * P + r) * r ≤ r)
    (hcon : ‖z‖ * (2 * (P + r)) < 1) :
    ∃ u : Segment State, ‖u - p‖ ≤ r ∧
      mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a u = u ∧
      u 0 = a :=
  exists_mildStep _ _ (fun t _ => norm_heatSemigroup_le z hz t) (heatSemigroup_at_zero z hz)
    _ _ _ (norm_heatBilinear_apply_le z) (norm_nonneg z) hP hδ hr hself hcon

end RadiiPolynomial.Examples.Fourier.ComplexHeat
