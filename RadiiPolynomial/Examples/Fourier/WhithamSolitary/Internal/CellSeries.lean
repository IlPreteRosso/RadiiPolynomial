import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesActions
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def band (p : WaveData) : Finset ℤ := Finset.Icc (-(p.order:ℤ)) p.order
def centerCoeff (p : WaveData) (k : ℤ) : ℂ := storedCenter p k.natAbs
def cellEll (m : GraphModel) (p : WaveData) (k : ℤ) : ℝ :=
  whithamSymbol m.surfaceTension (cellFrequency p.halfWidth k)-m.speed

private theorem alpha_nonneg (m : GraphModel) (p : WaveData) (hν : 0≤m.lift) : 0≤alpha m p := by
  unfold alpha;positivity

private theorem inverseEll (m : GraphModel) (p : WaveData) (hg : HasSymbolGap m) (k : ℤ) :
    |1/cellEll m p k| ≤ 1/m.gap := by
  rw [abs_div,abs_one]
  exact one_div_le_one_div_of_le m.gap_pos (hg _)

def cellDerivative (m : GraphModel) (p : WaveData) (hν : 0≤m.lift) (hg : HasSymbolGap m) :
    SeriesL2 →L[ℂ] SeriesL2 :=
  seriesDerivative (band p) (centerCoeff p) (alpha m p) (alpha_nonneg m p hν)
    (cellEll m p) (1/m.gap) (one_div_nonneg.mpr m.gap_pos.le) (inverseEll m p hg)

theorem cellDerivative_coeff (m : GraphModel) (p : WaveData) (hν : 0≤m.lift) (hg : HasSymbolGap m)
    (x : SeriesL2) (i : ℤ) :
    cellDerivative m p hν hg x i = x i + ∑ r∈band p, 2*centerCoeff p r *
      ((lambdaAt (alpha m p) i/(cellEll m p (i-r)*lambdaAt (alpha m p) (i-r)):ℝ):ℂ) * x (i-r) := by
  simpa only [cellDerivative,ratioAt, sub_add_cancel] using
    seriesDerivative_coeff (band p) (centerCoeff p) (alpha m p) (alpha_nonneg m p hν)
      (cellEll m p) (1/m.gap) (one_div_nonneg.mpr m.gap_pos.le) (inverseEll m p hg) x i

theorem lambda_signed (m : GraphModel) (p : WaveData) (j : ℤ) :
    lambdaAt (alpha m p) j=1+m.lift*(cellFrequency p.halfWidth j)^2 := by
  unfold lambdaAt alpha cellFrequency
  ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
