import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveSeriesEndpoint
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PhysicalProfile
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Statement

noncomputable section
open Metric
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

theorem observed_profiles_of_actual_bilateral_defects
    (hg : ∀ x, IsRealEvenSeries x →
      ‖x-seriesB gravityMatrix (fun i => (gravityTail i:ℝ)) (gravityTerms.derivativeSeries x)‖ ≤ (127/1000)*‖x‖)
    (hc : ∀ x, IsRealEvenSeries x →
      ‖x-seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ)) (capillaryTerms.derivativeSeries x)‖ ≤ (118/1000)*‖x‖) :
    ObservedWhithamPair := by
  obtain ⟨u,hu,v,hv,hgF,hcF,hg0,hc0,hΔ⟩ := paired_waves_of_actual_bilateral_defects hg hc
  rw [Metric.mem_ball,dist_eq_norm] at hu hv
  have hgdist : ‖u-gravityGraphCenter‖ < (4/10^7 : ℝ) := by
    simpa [gravityDerivativeBudget] using hu
  have hcdist : ‖v-capillaryGraphCenter‖ < (3/2500000 : ℝ) := by
    simpa [capillaryDerivativeBudget,capillaryLocalizationBudget,capillaryCoarseBudget,capillaryReplayBudget] using hv
  have hgObs (x : ℝ) : |graphRealize gravityModel u x-gravity.center x| ≤ (8/10^6 : ℝ) := by
    have h := abs_graphRealize_sub_le gravityModel u gravityGraphCenter x
    rw [gravityGraphCenter_realize] at h
    have hG : 2/gravityModel.gap = (20:ℝ) := by norm_num [gravityModel]
    rw [hG] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hgdist.le (by norm_num : (0:ℝ)≤20)).trans (by norm_num))
  have hcObs (x : ℝ) : |graphRealize capillaryModel v x-capillary.center x| ≤ (12/10^6 : ℝ) := by
    have h := abs_graphRealize_sub_le capillaryModel v capillaryGraphCenter x
    rw [capillaryGraphCenter_realize] at h
    have hG : 2/capillaryModel.gap = (10:ℝ) := by norm_num [capillaryModel]
    rw [hG] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hcdist.le (by norm_num : (0:ℝ)≤10)).trans (by norm_num))
  exact ⟨u,v,hgF,hcF,graphRealize_continuous _ _,graphRealize_even _ _,graphRealize_decays _ _,
    graphRealize_continuous _ _,graphRealize_even _ _,graphRealize_decays _ _,
    hgObs,hcObs,hg0,hc0,hΔ⟩

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
