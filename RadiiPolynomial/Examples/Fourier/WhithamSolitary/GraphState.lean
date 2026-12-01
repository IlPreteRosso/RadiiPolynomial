import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Certificate
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Fourier.LpSpace

/-!
The preconditioned variable lives in real even L² of the spectral line.
Recover the physical coefficient function by division by the positive graph
weight. The positivity and reciprocal integrability make the resulting
Fourier inversion a bounded point observation.
-/

noncomputable section
open MeasureTheory Set
open scoped FourierTransform ENNReal RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The real-line multiplier weight for the graph norm in Eq. (5). -/
def graphWeight (T c ν : ℝ) (ξ : ℝ) : ℝ :=
  |whithamSymbol T (2 * Real.pi * ξ) - c| * (1 + ν * (2 * Real.pi * ξ)^2)

theorem graphWeight_measurable (T c ν : ℝ) : Measurable (graphWeight T c ν) := by
  unfold graphWeight
  have h := (whithamSymbol_measurable T).comp (by fun_prop : Measurable (fun ξ : ℝ => 2 * Real.pi * ξ))
  exact (continuous_abs.measurable.comp (h.sub measurable_const)).mul (by fun_prop)

abbrev SpectralL2 := Lp ℝ 2 (volume : Measure ℝ)

def reflectSpectral : SpectralL2 →L[ℝ] SpectralL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun ξ : ℝ => -ξ)
    (Measure.measurePreserving_neg (volume : Measure ℝ))).toContinuousLinearMap

def evenSpectralSubmodule : Submodule ℝ SpectralL2 :=
  (reflectSpectral - ContinuousLinearMap.id ℝ SpectralL2).ker

/-- Weighted spectral coordinates of the graph state. -/
abbrev GraphState := evenSpectralSubmodule

instance : CompleteSpace GraphState :=
  (reflectSpectral - ContinuousLinearMap.id ℝ SpectralL2).isClosed_ker.completeSpace_coe

theorem graphState_even (u : GraphState) :
    (fun ξ : ℝ => (u.1 : ℝ → ℝ) (-ξ)) =ᵐ[volume] (u.1 : ℝ → ℝ) := by
  have hzero : (reflectSpectral - ContinuousLinearMap.id ℝ SpectralL2) u.1 = 0 := u.2
  have h : reflectSpectral u.1 = u.1 := sub_eq_zero.1 hzero
  exact (Lp.coeFn_compMeasurePreserving u.1 (Measure.measurePreserving_neg _)).symm.trans
    (by rw [show Lp.compMeasurePreserving (fun ξ : ℝ => -ξ) (Measure.measurePreserving_neg _) u.1 =
      reflectSpectral u.1 from rfl, h])

/-- Parameters fixing the physical return from one graph norm. -/
structure GraphModel where
  surfaceTension : ℝ
  speed : ℝ
  lift : ℝ
  gap : ℝ
  gap_pos : 0 < gap
  lower : ∀ ξ, gap * (1+ξ^2) ≤ graphWeight surfaceTension speed lift ξ

def GraphModel.weight (m : GraphModel) : ℝ → ℝ :=
  graphWeight m.surfaceTension m.speed m.lift

theorem GraphModel.weight_pos (m : GraphModel) (ξ : ℝ) : 0 < m.weight ξ :=
  (mul_pos m.gap_pos (by positivity)).trans_le (m.lower ξ)

def gravityModel : GraphModel :=
  ⟨0, 11/10, 4/Real.pi^2, 1/10, by norm_num,
    graphWeight_lower (by norm_num) gravity_gap graphWeight_scales.1⟩

def capillaryModel : GraphModel :=
  ⟨3, 4/5, 3, 1/5, by norm_num,
    graphWeight_lower (by norm_num) capillary_gap graphWeight_scales.2⟩

/-- Divide the L² graph coordinate back to the physical Fourier coefficient. -/
def graphSpectrum (m : GraphModel) (u : GraphState) (ξ : ℝ) : ℂ :=
  ((u.1 : ℝ → ℝ) ξ : ℂ) * (↑((m.weight ξ)⁻¹) : ℂ)

theorem graphSpectrum_integrable (m : GraphModel) (u : GraphState) :
    Integrable (graphSpectrum m u) volume := by
  have hq := (reciprocalWeight m.gap_pos (graphWeight_measurable _ _ _) m.lower).1
  have hu : MemLp (fun ξ : ℝ => ((u.1 : ℝ → ℝ) ξ : ℂ)) 2 volume :=
    (Lp.memLp u.1).ofReal
  exact hu.integrable_mul hq

/-- Real physical realization via continuous inverse Fourier transformation. -/
def graphRealize (m : GraphModel) (u : GraphState) (x : ℝ) : ℝ :=
  (𝓕⁻ (graphSpectrum m u) x).re

theorem graphSpectrum_weighted (m : GraphModel) (u : GraphState) (ξ : ℝ) :
    (m.weight ξ : ℂ) * graphSpectrum m u ξ = ((u.1 : ℝ → ℝ) ξ : ℂ) := by
  have hp : (m.weight ξ : ℂ) ≠ 0 := by exact_mod_cast (m.weight_pos ξ).ne'
  unfold graphSpectrum
  rw [Complex.ofReal_inv, mul_left_comm, mul_inv_cancel₀ hp, mul_one]

theorem norm_real_spectralL2 (u : SpectralL2) :
    (∫ ξ : ℝ, ‖(u ξ : ℂ)‖ ^ (2 : ℝ)) ^ (1/2 : ℝ) = ‖u‖ := by
  have hh := real_inner_self_eq_norm_sq u
  rw [MeasureTheory.L2.inner_def] at hh
  simp only [real_inner_self_eq_norm_sq] at hh
  simp_rw [Complex.norm_real, Real.rpow_two]
  rw [hh, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]

theorem abs_graphRealize_le (m : GraphModel) (u : GraphState) (x : ℝ) :
    |graphRealize m u x| ≤ (2/m.gap)*‖u‖ := by
  have hmem : MemLp (fun ξ => (m.weight ξ : ℂ)*graphSpectrum m u ξ) 2 volume := by
    simpa only [graphSpectrum_weighted] using
      (show MemLp (fun ξ => ((u.1 : ℝ → ℝ) ξ : ℂ)) 2 volume from (Lp.memLp u.1).ofReal)
  have hnorm : (∫ ξ, ‖(m.weight ξ : ℂ) * graphSpectrum m u ξ‖ ^ (2 : ℝ)) ^
      (1/2 : ℝ) ≤ ‖u‖ := by
    simp_rw [graphSpectrum_weighted]
    exact (norm_real_spectralL2 u.1).le
  exact (Complex.abs_re_le_norm _).trans (weightedFourier_error m.gap_pos
    (graphWeight_measurable _ _ _) m.lower hmem hnorm x)

theorem graphRealize_add (m : GraphModel) (u v : GraphState) (x : ℝ) :
    graphRealize m (u+v) x = graphRealize m u x + graphRealize m v x := by
  have he : graphSpectrum m (u+v) =ᵐ[volume] graphSpectrum m u + graphSpectrum m v := by
    filter_upwards [Lp.coeFn_add u.1 v.1] with ξ hξ
    change (↑((u.1+v.1 : SpectralL2) ξ) : ℂ) * (↑((m.weight ξ)⁻¹) : ℂ) = _
    rw [show (u.1+v.1 : SpectralL2) ξ = u.1 ξ+v.1 ξ from hξ]
    simp [graphSpectrum, add_mul]
  unfold graphRealize
  rw [Real.fourierInv_congr_ae he]
  simp only [Real.fourierInv_eq_fourier_neg]
  have h := VectorFourier.fourierIntegral_add (e := Real.fourierChar) (μ := (volume : Measure ℝ))
    (L := innerₗ ℝ) Real.continuous_fourierChar (by fun_prop)
    (graphSpectrum_integrable m u) (graphSpectrum_integrable m v)
  exact Complex.add_re _ _ ▸ congrArg Complex.re (congrFun h (-x))

theorem abs_graphRealize_sub_le (m : GraphModel) (u v : GraphState) (x : ℝ) :
    |graphRealize m u x - graphRealize m v x| ≤ (2/m.gap)*‖u-v‖ := by
  have he := graphRealize_add m (u-v) v x
  rw [sub_add_cancel] at he
  rw [show graphRealize m u x - graphRealize m v x = graphRealize m (u-v) x by linarith]
  exact abs_graphRealize_le m (u-v) x

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
