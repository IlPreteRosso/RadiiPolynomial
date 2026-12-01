import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellCalculus
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def interiorCenter (p : WaveData) : ℝ → ℝ :=
  cosineTable (p.halfWidth : ℝ) (fun n => (p.projected n : ℝ))

/-- The real-line lifted residual evaluated directly at the continuous
archived center, with its actual Fourier multiplier. -/
def centerLiftedSpectrum (m : GraphModel) (p : WaveData) (ξ : ℝ) : ℂ :=
  (lift m.lift ξ : ℂ) *
    (((whithamSymbol m.surfaceTension (2*Real.pi*ξ)-m.speed : ℝ) : ℂ) *
      𝓕 (fun x => (p.center x : ℂ)) ξ +
        𝓕 (fun x => ((p.center x)^2 : ℂ)) ξ)

def periodicCenterResidual (m : GraphModel) (p : WaveData) (hd : 0 < (p.halfWidth : ℝ)) (k : ℤ) : ℂ :=
  let q := cellFrequency p.halfWidth k
  ((1+m.lift*q^2 : ℝ) : ℂ) *
    (((whithamSymbol m.surfaceTension q-m.speed : ℝ) : ℂ) *
      periodCoeff hd (fun x => (interiorCenter p x : ℂ)) k +
      periodCoeff hd (fun x => ((interiorCenter p x)^2 : ℂ)) k)

/-- The period-cell residual is exactly the sampling row of the actual
real-line lifted residual at the archived center. This uses the zero extension
for both the linear and squared terms, and retains the (2d) factor. -/
theorem centerLiftedSpectrum_sample (m : GraphModel) (p : WaveData) (hd : 0 < (p.halfWidth : ℝ)) (k : ℤ) :
    centerLiftedSpectrum m p ((k : ℝ)/(2*(p.halfWidth : ℝ))) =
      (2*(p.halfWidth : ℂ)) * periodicCenterResidual m p hd k := by
  let d : ℝ := p.halfWidth
  have h₁ : (fun x => (p.center x : ℂ)) =
      (Ioo (-d) d).indicator (fun x => (interiorCenter p x : ℂ)) := by
    funext x
    by_cases hx : x ∈ Ioo (-d) d
    · simp [WaveData.center, zeroExtension, indicator_of_mem hx, d, interiorCenter]
    · simp [WaveData.center, zeroExtension, indicator_of_notMem hx, d]
  have h₂ : (fun x => ((p.center x)^2 : ℂ)) =
      (Ioo (-d) d).indicator (fun x => ((interiorCenter p x)^2 : ℂ)) := by
    funext x
    have hp := congrFun h₁ x
    by_cases hx : x ∈ Ioo (-d) d
    · simpa only [indicator_of_mem hx] using congrArg (fun z : ℂ => z^2) hp
    · have h0 : (p.center x : ℂ) = 0 := by simpa only [indicator_of_notMem hx] using hp
      simp [indicator_of_notMem hx, h0]
  have hq : 2*Real.pi*((k : ℝ)/(2*d)) = cellFrequency d k := by
    unfold cellFrequency
    field_simp [hd.ne']
  unfold centerLiftedSpectrum periodicCenterResidual lift
  rw [h₁, h₂, sample_fourier_cell hd, sample_fourier_cell hd, hq]
  dsimp only
  push_cast
  ring

/-- Recover the unweighted Fourier spectrum from the realized archived
center, as an identity of Lebesgue classes. -/
theorem graphSpectrum_eq_center_fourier (m : GraphModel) (hm : HasSymbolGap m)
    (hν : 0 ≤ m.lift) (p : WaveData) (u : GraphState)
    (hu : graphRealize m u = p.center) :
    graphSpectrum m u =ᵐ[volume] 𝓕 (fun x => (p.center x : ℂ)) := by
  let f := graphSpectrum m u
  have hf := graphSpectrum_integrable m u
  have hf₂ : MemLp f 2 volume := memLp_of_lifted hν hf.aestronglyMeasurable
    (lifted_graphSpectrum m hm u).1
  let F : ComplexL2 := hf₂.toLp f
  let v := fun x => (p.center x : ℂ)
  have he : v =ᵐ[volume] (fun x => (𝓕⁻ F : ComplexL2) x) := by
    have h₀ := inverse_fourier_ae_L2 hf hf₂
    filter_upwards [h₀] with x hx
    have h := graphRealize_complex m u x
    rw [hu] at h
    exact h.trans hx
  have hv₂ : MemLp v 2 volume := (Lp.memLp (𝓕⁻ F : ComplexL2)).ae_eq he.symm
  have hv : hv₂.toLp v = 𝓕⁻ F := Lp.ext (hv₂.coeFn_toLp.trans he)
  have hv₁ : Integrable v volume := (memLp_one_iff_integrable.1
    ((memLp_one_iff_integrable.2 p.center_integrable).ofReal))
  have hFourier := forward_fourier_ae_L2 hv₁ hv₂
  rw [hv, FourierInvPair.fourier_fourierInv_eq] at hFourier
  exact (hf₂.coeFn_toLp.symm.trans hFourier.symm)

/-- Read the actual abstract residual at the graph realization of the archived
center as the real-line lifted residual spectrum. -/
theorem residual_center_coeff (m : GraphModel) (hm : HasSymbolGap m)
    (hν : 0 ≤ m.lift) (p : WaveData) (u : GraphState)
    (hu : graphRealize m u = p.center)
    (F : GraphState → GraphState) (hF : EncodesFourierResidual m F) :
    (fun ξ => ((F u).1 ξ : ℂ)) =ᵐ[volume] centerLiftedSpectrum m p := by
  filter_upwards [hF u, graphSpectrum_eq_center_fourier m hm hν p u hu] with ξ h₁ h₂
  unfold centerLiftedSpectrum
  rw [h₁, fourierResidual, h₂, hu]
  simp only [lift, Complex.ofReal_pow]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
