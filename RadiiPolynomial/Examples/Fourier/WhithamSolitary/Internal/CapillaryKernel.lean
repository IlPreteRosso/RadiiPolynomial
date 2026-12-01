import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def capillaryEnvelope (x : ℝ) : ℝ := 8*(1+|x|) ^ (-3/2 : ℝ)

theorem capillaryEnvelope_eq (x : ℝ) :
    capillaryEnvelope x = 8 / ((1+|x|)*Real.sqrt (1+|x|)) := by
  have h : 0 < 1+|x| := by positivity
  unfold capillaryEnvelope
  rw [show (-3/2 : ℝ) = -(1+1/2) by norm_num, Real.rpow_neg h.le,
    Real.rpow_add h, Real.rpow_one, Real.sqrt_eq_rpow]
  exact (div_eq_mul_inv _ _).symm

private theorem capillaryEnvelope_even : Function.Even capillaryEnvelope := by
  intro x
  simp [capillaryEnvelope]

private theorem integral_envelope_Ioi : ∫ x in Ioi (0 : ℝ), capillaryEnvelope x = 16 := by
  let g := fun x : ℝ => x^(-3/2 : ℝ)
  have he : ∫ x in Ioi (0 : ℝ), g (x+1) = ∫ x in Ioi (1 : ℝ), g x := by
    have hm := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
      (Homeomorph.addRight (1 : ℝ)).measurableEmbedding g (Ioi 1)
    have hset : (fun x : ℝ => x+1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by
      ext x; simp
    rwa [hset] at hm
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1) (c := 1) (by norm_num)
  calc
    _ = ∫ x in Ioi (0 : ℝ), 8*g (x+1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      unfold capillaryEnvelope g
      rw [abs_of_pos hx, add_comm]
    _ = _ := by
      rw [integral_const_mul, he, h]
      norm_num

private theorem integrable_envelope_Ioi : IntegrableOn capillaryEnvelope (Ioi (0 : ℝ)) := by
  let g := fun x : ℝ => x^(-3/2 : ℝ)
  have hm := (measurePreserving_add_right (volume : Measure ℝ) 1).integrableOn_comp_preimage
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding (f := g) (s := Ioi 1)
  have hset : (fun x : ℝ => x+1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; simp
  rw [hset] at hm
  have hg : IntegrableOn (g ∘ fun x : ℝ => x+1) (Ioi 0) :=
    hm.2 (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  have hi : IntegrableOn (fun x : ℝ => 8 * g (x+1)) (Ioi 0) := hg.const_mul 8
  apply hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
  unfold capillaryEnvelope g
  change 0 < x at hx
  simp only [abs_of_pos hx]
  rw [add_comm]

private theorem integral_envelope_Iic : ∫ x in Iic (0 : ℝ), capillaryEnvelope x = 16 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding capillaryEnvelope (Ioi 0)
  have hs : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  rw [hs, Measure.restrict_congr_set Iio_ae_eq_Iic] at h
  have ho : ∀ x : ℝ, capillaryEnvelope (-x) = capillaryEnvelope x := capillaryEnvelope_even
  simpa only [ho, integral_envelope_Ioi] using h

theorem integrable_capillaryEnvelope : Integrable capillaryEnvelope := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := capillaryEnvelope) (s := Ioi 0)
  have hs : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  rw [hs] at h
  have hv : IntegrableOn capillaryEnvelope (Iic 0) := by
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    have ho : (capillaryEnvelope ∘ (Neg.neg : ℝ → ℝ)) = capillaryEnvelope :=
      funext capillaryEnvelope_even
    rw [ho] at h
    exact h.2 integrable_envelope_Ioi
  apply integrableOn_univ.mp
  simpa only [Ioi_union_Iic] using integrable_envelope_Ioi.union hv

private theorem capillaryEnvelope_tendsto : Tendsto capillaryEnvelope atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  let F := fun x : ℝ => x^(-3/2 : ℝ)
  have hf : Tendsto F atTop (𝓝 (0 : ℝ)) := by
    unfold F
    rw [show (-3/2 : ℝ) = -(3/2) by ring]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hr := hf.comp h₁
  have hh : Tendsto (fun x : ℝ => 8*(1+x)^(-3/2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have he : (fun x : ℝ => 8*(F ∘ fun x : ℝ => 1+x) x) = (fun x : ℝ => 8*(1+x)^(-3/2 : ℝ)) := rfl
    simpa only [mul_zero, he] using hr.const_mul 8
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [capillaryEnvelope, abs_of_nonneg hx]

theorem capillary_residual_even :
    Function.Even (fun x : ℝ => residualStripSymbol capillaryModel x) := by
  intro x
  change dispersionRoot 3 ((-x : ℝ):ℂ) / (1+(3 : ℂ)*((-x : ℝ):ℂ)^2) =
    dispersionRoot 3 (x:ℂ) / (1+(3 : ℂ)*(x:ℂ)^2)
  rw [dispersionRoot_ofReal (by norm_num), dispersionRoot_ofReal (by norm_num),
    whithamSymbol_neg, Complex.ofReal_neg, neg_sq]

theorem capillary_residual_kernel_decay (t : ℝ) :
    ‖inverseKernel (residualStripSymbol capillaryModel) t‖ ≤ 6*Real.exp (-(1/4)*|t|) := by
  apply kernel_of_uniform_envelope (by norm_num) _ (fun _ h => capillary_residualStripSymbol_analytic h)
    capillary_residual_even capillaryEnvelope integrable_capillaryEnvelope
  · rw [← integral_add_compl measurableSet_Ioi integrable_capillaryEnvelope, compl_Ioi,
      integral_envelope_Ioi, integral_envelope_Iic]
    linarith [Real.pi_gt_three]
  · exact capillaryEnvelope_even
  · exact capillaryEnvelope_tendsto
  · intro z hz
    rw [capillaryEnvelope_eq]
    exact capillary_residual_symbol_norm hz

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
