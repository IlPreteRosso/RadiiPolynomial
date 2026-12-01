import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesParity
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CombinedEndpoint
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesPreconditioner

noncomputable section
open Complex MeasureTheory Metric ContinuousLinearMap
open scoped ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem signedWeight_eq_evenWeightCoeff {N : ℕ} (W : Fin (N+1)→ℝ) (r : ℤ) :
    signedWeight W r=evenWeightCoeff W r := by
  unfold signedWeight evenWeightCoeff
  by_cases h : r.natAbs≤N
  · rw [dite_eq_left h,dite_eq_left (by omega)]
  · rw [dite_eq_right h,dite_eq_right (by omega)]

private theorem seriesB_coeff_actual {N : ℕ} (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1)→ℝ) (x : SeriesL2) (i : ℤ) :
    seriesB U W x i =
      if hi : i.natAbs < N+1 then
        ∑ j : Fin (N+1), (U ⟨i.natAbs,hi⟩ j:ℂ)*x (j.val:ℤ)
      else
        ∑ r∈Finset.Icc (-(N:ℤ)) (N:ℤ), evenWeightCoeff W r*x (i-r) := by
  rw [seriesB_coeff]
  by_cases h : i.natAbs≤N
  · rw [dite_eq_left h,dite_eq_left (by omega)]
  · rw [dite_eq_right h,dite_eq_right (by omega)]
    simp only [signedWeight_eq_evenWeightCoeff]

theorem paired_waves_of_actual_bilateral_defects
    (hg : ∀ x, IsRealEvenSeries x →
      ‖x-seriesB gravityMatrix (fun i => (gravityTail i:ℝ)) (gravityTerms.derivativeSeries x)‖ ≤ (127/1000)*‖x‖)
    (hc : ∀ x, IsRealEvenSeries x →
      ‖x-seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ)) (capillaryTerms.derivativeSeries x)‖ ≤ (118/1000)*‖x‖) :
    ∃ u ∈ ball gravityGraphCenter (gravityDerivativeBudget.radius : ℝ),
      ∃ v ∈ ball capillaryGraphCenter (capillaryDerivativeBudget.radius : ℝ),
        solvesFourier gravityModel u ∧ solvesFourier capillaryModel v ∧
        (3/20 : ℝ) < graphRealize gravityModel u 0 ∧
        graphRealize capillaryModel v 0 < (-3/10 : ℝ) ∧
        (9/20 : ℝ) < graphRealize gravityModel u 0 - graphRealize capillaryModel v 0 := by
  apply paired_waves_of_periodic_defects
  · exact gravityTerms.physical_defect_of_series gravityMatrix (fun i => (gravityTail i:ℝ))
      (seriesB gravityMatrix (fun i => (gravityTail i:ℝ))) gravityTerms.derivativeSeries_realEven
      (fun x _ i => seriesB_coeff_actual gravityMatrix (fun i => (gravityTail i:ℝ)) x i)
      (by norm_num) hg
  · exact capillaryTerms.physical_defect_of_series capillaryMatrix (fun i => (capillaryTail i:ℝ))
      (seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ))) capillaryTerms.derivativeSeries_realEven
      (fun x _ i => seriesB_coeff_actual capillaryMatrix (fun i => (capillaryTail i:ℝ)) x i)
      (by norm_num) hc

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
