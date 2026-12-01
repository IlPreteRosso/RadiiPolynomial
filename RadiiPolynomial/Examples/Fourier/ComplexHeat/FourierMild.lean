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
  let term (k : ℤ) (t : ℝ) : State := single k (heatMultiplier z t k * coeff a k)
  have hsum (t : ℝ) : (∑' k, term k t) = heatSemigroup z hz t a := by
    rw [← (hasSum_single_coeff ENNReal.one_ne_top (heatSemigroup z hz t a)).tsum_eq]
    exact tsum_congr fun k => congrArg (single k) (coeff_heatSemigroup z hz t a k).symm
  simp_rw [← hsum]
  refine continuous_tsum (u := fun k => ‖coeff a k‖) ?_ (summable_coeff_norm a) ?_
  · intro k
    have hk : Continuous (fun t => heatMultiplier z t k * coeff a k) := by
      unfold heatMultiplier
      fun_prop
    have heq : term k = fun t => (heatMultiplier z t k * coeff a k) • (single k 1 : State) :=
      funext fun t => single_eq_smul k _
    rw [heq]
    exact hk.smul continuous_const
  · intro k t
    change ‖(single k (heatMultiplier z t k * coeff a k) : State)‖ ≤ _
    rw [norm_single, WeightedScalar.fiberTrivialization_weight, mul_one, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_heatMultiplier_le hz t k) (norm_nonneg (coeff a k))

theorem continuous_heatSemigroup (z : ℂ) (hz : 0 ≤ z.re) :
    Continuous (fun a : ℝ × State => heatSemigroup z hz a.1 a.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun t => ?_)
    (continuous_heatSemigroup_apply z hz)
  exact ContinuousLinearMap.lipschitzWith_of_opNorm_le
    (f := heatSemigroup z hz t) (K := 1) (norm_heatSemigroup_le z hz t)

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
