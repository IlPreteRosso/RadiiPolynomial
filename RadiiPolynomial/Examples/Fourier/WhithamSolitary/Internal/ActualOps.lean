import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentKernels
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesPreconditioner
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolBounds
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem caseLift (w : WaveCase) : 0≤(caseModel w).lift := by
  cases w <;> simp [caseModel,gravityModel,capillaryModel]; positivity
theorem caseGap (w : WaveCase) : HasSymbolGap (caseModel w) := by
  cases w
  · exact gravity_hasSymbolGap
  · exact capillary_hasSymbolGap

def D (w : WaveCase) := cellDerivative (caseModel w) w.data (caseLift w) (caseGap w)
def B (w : WaveCase) := seriesB (caseMatrix w) (fun i => (wCaseFn w i:ℝ))
def waveDefect (w : WaveCase) : SeriesL2 →L[ℂ] SeriesL2 := ContinuousLinearMap.id ℂ _ - (B w).comp (D w)

theorem ell_abs (w : WaveCase) (k : ℤ) :
    cellEll (caseModel w) w.data k=cellEll (caseModel w) w.data k.natAbs := by
  unfold cellEll
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    rw [show cellFrequency (w.data.halfWidth:ℝ) (Int.negSucc n) =
      -cellFrequency (w.data.halfWidth:ℝ) (Int.negSucc n).natAbs by
        unfold cellFrequency;simp [Int.natAbs];ring,whithamSymbol_neg]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
