import RadiiPolynomial.Examples.Fourier.WhithamSolitary.GraphState
import Mathlib.Analysis.Fourier.Inversion

/-!
A real even physical center can be encoded on the graph carrier once its
weighted Fourier transform is known to be square integrable.
-/

noncomputable section
open MeasureTheory Set
open scoped FourierTransform ComplexConjugate ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem GraphModel.weight_even (m : GraphModel) : Function.Even m.weight := by
  intro ξ
  unfold GraphModel.weight graphWeight
  rw [mul_neg, whithamSymbol_neg, neg_sq]

private def complexProfile (v : ℝ → ℝ) : ℝ → ℂ := fun x => (v x : ℂ)

private theorem fourier_real_even {v : ℝ → ℝ} (hv : Function.Even v) :
    Function.Even (𝓕 (complexProfile v)) := by
  intro ξ
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  have he : (fun x => complexProfile v (-x)) = complexProfile v :=
    funext (fun x => congrArg Complex.ofReal (hv x))
  rw [he]

private theorem fourier_real_conj (v : ℝ → ℝ) (ξ : ℝ) :
    conj (𝓕 (complexProfile v) ξ) = 𝓕 (complexProfile v) (-ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  congr 1
  funext x
  simp only [complexProfile, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem fourier_real_of_even {v : ℝ → ℝ} (hv : Function.Even v) (ξ : ℝ) :
    ((𝓕 (complexProfile v) ξ).re : ℂ) = 𝓕 (complexProfile v) ξ := by
  have h := congrArg Complex.im ((fourier_real_conj v ξ).trans (fourier_real_even hv ξ))
  rw [Complex.conj_im] at h
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

/-- The real even Fourier graph coordinates of a physical input. -/
def weightedSpectrum (m : GraphModel) (v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  m.weight ξ * (𝓕 (complexProfile v) ξ).re

private theorem weightedSpectrum_even (m : GraphModel) {v : ℝ → ℝ} (hv : Function.Even v) :
    Function.Even (weightedSpectrum m v) := by
  intro ξ
  simp only [weightedSpectrum, m.weight_even ξ, fourier_real_even hv ξ]

/-- Encoding and physical return agree with Fourier inversion at a continuous
even center. The weighted membership is the only graph-coordinate requirement. -/
theorem exists_graph_center (m : GraphModel) {v : ℝ → ℝ} (hcont : Continuous v)
    (hint : Integrable v volume) (heven : Function.Even v)
    (hweighted : MemLp (weightedSpectrum m v) 2 volume) :
    ∃ u : GraphState,
      (u.1 : ℝ → ℝ) =ᵐ[volume] weightedSpectrum m v ∧ graphRealize m u = v := by
  let f : SpectralL2 := hweighted.toLp (weightedSpectrum m v)
  have hf_even : f ∈ evenSpectralSubmodule := by
    change reflectSpectral f - f = 0
    apply sub_eq_zero.2
    let hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    change Lp.compMeasurePreserving (fun ξ : ℝ => -ξ) hneg f = f
    unfold f
    rw [Lp.toLp_compMeasurePreserving hweighted hneg]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (weightedSpectrum_even m heven))
  let u : GraphState := ⟨f, hf_even⟩
  have h₀ : (u.1 : ℝ → ℝ) =ᵐ[volume] weightedSpectrum m v := hweighted.coeFn_toLp
  have heq : graphSpectrum m u =ᵐ[volume] 𝓕 (complexProfile v) := by
    filter_upwards [h₀] with ξ hξ
    have hn : (m.weight ξ : ℂ) ≠ 0 := by exact_mod_cast (m.weight_pos ξ).ne'
    rw [graphSpectrum, hξ]
    simp only [weightedSpectrum, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [fourier_real_of_even heven ξ, mul_comm (↑(m.weight ξ) : ℂ), mul_assoc,
      mul_inv_cancel₀ hn, mul_one]
  have hintFourier : Integrable (𝓕 (complexProfile v)) volume :=
    (graphSpectrum_integrable m u).congr heq
  have hintComplex : Integrable (complexProfile v) volume :=
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hint).ofReal)
  have hret := (Complex.continuous_ofReal.comp hcont).fourierInv_fourier_eq hintComplex hintFourier
  change 𝓕⁻ (𝓕 (complexProfile v)) = complexProfile v at hret
  refine ⟨u, h₀, funext fun x => ?_⟩
  rw [graphRealize, Real.fourierInv_congr_ae heq, hret]
  rfl

private theorem cosineTable_continuous {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) :
    Continuous (cosineTable d W) := by
  unfold cosineTable
  fun_prop

private theorem cosineTable_even {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) :
    Function.Even (cosineTable d W) := by
  intro x
  simp [cosineTable, mul_neg, Real.cos_neg]

theorem WaveData.center_even (w : WaveData) : Function.Even w.center := by
  intro x
  unfold WaveData.center zeroExtension
  have he : -x ∈ Ioo (-(w.halfWidth : ℝ)) w.halfWidth ↔
      x ∈ Ioo (-(w.halfWidth : ℝ)) w.halfWidth := by
    simp only [mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  simp only [indicator_apply, he, cosineTable_even _ _ x]

theorem WaveData.center_integrable (w : WaveData) : Integrable w.center volume := by
  unfold WaveData.center zeroExtension
  apply (integrable_indicator_iff measurableSet_Ioo).2
  exact (cosineTable_continuous _ _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem WaveData.center_continuous (w : WaveData) (hd : 0 < w.halfWidth)
    (hw : w.projectionChecks) : Continuous w.center := by
  unfold WaveData.center zeroExtension
  apply continuous_indicator
  · intro x hx
    have hD : 0 < (w.halfWidth : ℝ) := by exact_mod_cast hd
    rw [frontier_Ioo (by linarith : -(w.halfWidth : ℝ) < w.halfWidth)] at hx
    have h := (w.projected_traces hw).1
    rw [← cosine_boundary (show (w.halfWidth : ℝ) ≠ 0 from hD.ne')] at h
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx, cosineTable_even]
      exact h
    · rwa [hx]
  · exact (cosineTable_continuous _ _).continuousOn

theorem WaveData.exists_realized_center (w : WaveData) (m : GraphModel)
    (hd : 0 < w.halfWidth) (hw : w.projectionChecks)
    (hweighted : MemLp (weightedSpectrum m w.center) 2 volume) :
    ∃ u : GraphState, graphRealize m u = w.center := by
  obtain ⟨u, _, hu⟩ := exists_graph_center m (w.center_continuous hd hw) w.center_integrable
    w.center_even hweighted
  exact ⟨u, hu⟩

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
