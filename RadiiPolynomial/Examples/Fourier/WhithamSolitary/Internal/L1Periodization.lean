import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Periodization of an integrable kernel uses Bochner summability, so
it accommodates the integrable singularity of the third symbol. -/

noncomputable section
open MeasureTheory Set
open scoped Interval FourierTransform RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

private theorem integral_cells_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 < d) {f : ℝ → E} (hf : Integrable f) :
    HasSum (fun n : ℤ => ∫ x in Ioo (-d) d, f (x+(2*d)*(n : ℝ))) (∫ x, f x) := by
  let T := 2*d
  have hT : 0 < T := by dsimp [T]; positivity
  let g := fun x : ℝ => f (T*x)
  have hg : Integrable g := hf.comp_mul_left' hT.ne'
  have h := (hg.hasSum_intervalIntegral (-1/2)).const_smul T
  have hFull : (T • ∫ x, g x) = ∫ x, f x := by
    change T • (∫ x, f (T*x)) = _
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hT), smul_smul,
      mul_inv_cancel₀ hT.ne', one_smul]
  rw [hFull] at h
  convert h using 1
  funext n
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hScale := intervalIntegral.smul_integral_comp_mul_left
    (a := -1/2+(n : ℝ)) (b := -1/2+(n : ℝ)+1) f T
  have hmove := intervalIntegral.integral_comp_add_right (a := -d) (b := d) f (T*(n : ℝ))
  dsimp only [g]
  rw [hScale, hmove]
  have hL : T*(-1/2+(n : ℝ)) = -d+T*(n : ℝ) := by dsimp [T]; ring
  have hR : T*(-1/2+(n : ℝ)+1) = d+T*(n : ℝ) := by dsimp [T]; ring
  rw [hL, hR]

private def cellPhase (d : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((cellFrequency d k*x : ℝ) : ℂ))

private theorem cellPhase_periodic {d : ℝ} (hd : 0 < d) (k n : ℤ) (x : ℝ) :
    cellPhase d k (x+(2*d)*(n : ℝ)) = cellPhase d k x := by
  unfold cellPhase
  rw [show -Complex.I * ((cellFrequency d k*(x+(2*d)*(n : ℝ)) : ℝ) : ℂ) =
    -Complex.I * ((cellFrequency d k*x : ℝ) : ℂ) +
    ((-k*n : ℤ) : ℂ)*(2*Real.pi*Complex.I) by
      unfold cellFrequency
      push_cast
      have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      field_simp
      ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem cellPhase_norm (d : ℝ) (k : ℤ) (x : ℝ) : ‖cellPhase d k x‖ = 1 := by
  simp [cellPhase, Complex.norm_exp, Complex.mul_re]

/-- Period-cell Fourier coefficients of an \(L^1\) periodization. Unlike
the pointwise Poisson series the statement allows integrable singularities. -/
theorem periodCoeff_periodize_L1 {d : ℝ} (hd : 0 < d) {f : ℝ → ℂ} (hf : Integrable f) (k : ℤ) :
    periodCoeff hd (fun x => ∑' n : ℤ, f (x+(2*d)*(n : ℝ))) k =
      (((2*d)⁻¹ : ℝ) : ℂ) * 𝓕 f ((k : ℝ)/(2*d)) := by
  let g := fun x : ℝ => cellPhase d k x * f x
  have hg : Integrable g :=
    hf.bdd_mul (c := 1) (show Continuous (cellPhase d k) by unfold cellPhase; fun_prop).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (cellPhase_norm d k x).le)
  have hm (n : ℤ) : IntegrableOn (fun x => g (x+(2*d)*(n : ℝ))) (Ioo (-d) d) volume :=
    ((measurePreserving_add_right volume ((2*d)*(n : ℝ))).integrable_comp_of_integrable hg).integrableOn
  have hSwap := integral_tsum_of_summable_integral_norm hm
    (integral_cells_hasSum hd hg.norm).summable
  have hFourier : (∫ x, g x) = 𝓕 f ((k : ℝ)/(2*d)) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    unfold g cellPhase
    rw [smul_eq_mul]
    congr 2
    simp only [Real.inner_apply, cellFrequency, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp
  rw [periodCoeff_eq_integral hd, ← hFourier, Complex.ofReal_inv]
  congr 1
  rw [← (integral_cells_hasSum hd hg).tsum_eq, hSwap]
  apply integral_congr_ae
  filter_upwards with x
  change cellPhase d k x * (∑' n : ℤ, f (x+(2*d)*(n : ℝ))) = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold g
  rw [cellPhase_periodic hd]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
