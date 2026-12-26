import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Plancherel
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal SchwartzMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem reflectSpectral_coeff (f : SpectralL2) :
    (fun x => reflectSpectral f x) =ᵐ[volume] (fun x => f (-x)) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private theorem reflectSpectral_sq (f : SpectralL2) : reflectSpectral (reflectSpectral f)=f := by
  apply Lp.ext
  filter_upwards [reflectSpectral_coeff (reflectSpectral f),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (reflectSpectral_coeff f)] with x hx hx'

  rw [hx]
  simpa only [neg_neg,Function.comp_apply] using hx'

def evenAverage : SpectralL2 →L[ℝ] GraphState :=
  (((1/2 : ℝ) • (ContinuousLinearMap.id ℝ SpectralL2 + reflectSpectral)) :
    SpectralL2 →L[ℝ] SpectralL2).codRestrict evenSpectralSubmodule (fun f => by
      change reflectSpectral ((1/2:ℝ) • (f+reflectSpectral f)) -
        (1/2:ℝ) • (f+reflectSpectral f) = 0
      rw [map_smul,map_add,reflectSpectral_sq,add_comm f,sub_self])

private theorem evenAverage_surj : Function.Surjective evenAverage := by
  intro f
  refine ⟨f.1, Subtype.ext ?_⟩
  have h : reflectSpectral f.1 = f.1 := sub_eq_zero.1 f.2
  change (1/2:ℝ) • (f.1+reflectSpectral f.1) = f.1
  rw [h,← two_smul ℝ,smul_smul]
  norm_num

def denseEvenSchwartz (f : 𝓢(ℝ,ℝ)) : GraphState := evenAverage (f.toLp 2)

theorem denseRange_evenSchwartz : DenseRange denseEvenSchwartz := by
  let P := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure ℝ)
  have hP : DenseRange P := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact evenAverage_surj.denseRange.comp hP evenAverage.continuous

theorem denseEvenSchwartz_integrable (f : 𝓢(ℝ,ℝ)) :
    Integrable (((denseEvenSchwartz f).1 : SpectralL2) : ℝ → ℝ) := by
  let F : SpectralL2 := f.toLp 2
  have hA : (fun x => F x + reflectSpectral F x) =ᵐ[volume] fun x => f x+f (-x) := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp (two_ne_zero : (2 : ℝ≥0∞) ≠ 0))
    filter_upwards [f.coeFn_toLp (two_ne_zero : (2 : ℝ≥0∞) ≠ 0),
      reflectSpectral_coeff F,hneg] with x h₁ h₂ h₃
    change F x = f x at h₁
    change F (-x) = f (-x) at h₃
    rw [h₁,h₂,h₃]
  have hF : Integrable (fun x => f x) := f.integrable
  have hI : Integrable (fun x => f x+f (-x)) :=
    hF.add ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable hF)
  apply (hI.smul (1/2:ℝ)).congr
  filter_upwards [hA, Lp.coeFn_add F (reflectSpectral F),
    Lp.coeFn_smul (1/2:ℝ) (F+reflectSpectral F)] with x h₁ h₂ h₃
  change (1/2:ℝ) • (f x+f (-x)) = ((1/2:ℝ) • (F+reflectSpectral F)) x
  rw [h₃]
  change (1/2:ℝ) • (f x+f (-x)) = (1/2:ℝ) • ((F+reflectSpectral F) x)
  rw [h₂]
  change (1/2:ℝ) • (f x+f (-x)) = (1/2:ℝ) • (F x+reflectSpectral F x)
  rw [h₁]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
