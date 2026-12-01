import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicAssembly
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ObservedEndpoint

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

private theorem gravity_D_read :
    D .gravityCase = gravityTerms.derivativeSeries := by
  unfold D WaveTerms.derivativeSeries
  rfl

private theorem capillary_D_read :
    D .capillaryCase = capillaryTerms.derivativeSeries := by
  unfold D WaveTerms.derivativeSeries
  rfl

private theorem gravity_B_read :
    B .gravityCase = seriesB gravityMatrix (fun i => (gravityTail i:ℝ)) := rfl

private theorem capillary_B_read :
    B .capillaryCase = seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ)) := rfl

private theorem wave_defect_eval (w : WaveCase) (x : SeriesL2) :
    waveDefect w x=x-B w (D w x) := rfl

private theorem gravity_defect_read (x : SeriesL2) :
    waveDefect .gravityCase x =
      x-seriesB gravityMatrix (fun i => (gravityTail i:ℝ)) (gravityTerms.derivativeSeries x) := by
  calc
    _ = x-B .gravityCase (D .gravityCase x) := wave_defect_eval .gravityCase x
    _ = x-seriesB gravityMatrix (fun i => (gravityTail i:ℝ)) (D .gravityCase x) :=
      congrArg (fun A : SeriesL2 →L[ℂ] SeriesL2 => x-A (D .gravityCase x)) gravity_B_read
    _ = _ := congrArg
      (fun T : SeriesL2 →L[ℂ] SeriesL2 => x-seriesB gravityMatrix
        (fun i => (gravityTail i:ℝ)) (T x)) gravity_D_read

private theorem capillary_defect_read (x : SeriesL2) :
    waveDefect .capillaryCase x =
      x-seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ)) (capillaryTerms.derivativeSeries x) := by
  calc
    _ = x-B .capillaryCase (D .capillaryCase x) := wave_defect_eval .capillaryCase x
    _ = x-seriesB capillaryMatrix (fun i => (capillaryTail i:ℝ)) (D .capillaryCase x) :=
      congrArg (fun A : SeriesL2 →L[ℂ] SeriesL2 => x-A (D .capillaryCase x)) capillary_B_read
    _ = _ := congrArg
      (fun T : SeriesL2 →L[ℂ] SeriesL2 => x-seriesB capillaryMatrix
        (fun i => (capillaryTail i:ℝ)) (T x)) capillary_D_read

theorem observed_whitham_pair_of_pq (hpq : PQBound) : ObservedWhithamPair := by
  apply observed_profiles_of_actual_bilateral_defects
  · intro x hx
    calc
      _ = ‖waveDefect .gravityCase x‖ :=
        congrArg (fun y : SeriesL2 => ‖y‖) (gravity_defect_read x).symm
      _ ≤ _ := wave_defect_norm_of_pq hpq .gravityCase x hx.1 (real_bridge hx)
  · intro x hx
    calc
      _ = ‖waveDefect .capillaryCase x‖ :=
        congrArg (fun y : SeriesL2 => ‖y‖) (capillary_defect_read x).symm
      _ ≤ _ := wave_defect_norm_of_pq hpq .capillaryCase x hx.1 (real_bridge hx)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
