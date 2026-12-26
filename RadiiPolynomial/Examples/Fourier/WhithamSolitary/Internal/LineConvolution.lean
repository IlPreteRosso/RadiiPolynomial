import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.L2Multiplier
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.BochnerYoung
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Plancherel
import Mathlib.Analysis.Fourier.Convolution

/-! Readback of an integrable kernel as a Fourier multiplier on the entire
complex (L^2) space. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform ENNReal SchwartzMap Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def convolveOperator (K : ℝ → ℂ) (hK : Integrable K) : ComplexL2 →L[ℂ] ComplexL2 := by
  let F := fun u : ComplexL2 => ∫ t, K t • translateL2 u t
  apply LinearMap.mkContinuous (C:=∫ t, ‖K t‖) ({ toFun := F, map_add' := ?_, map_smul' := ?_ } : _ →ₗ[ℂ] _)
  · exact fun u => (translationIntegral_le K hK u).2
  · intro u v
    have h (t : ℝ) : K t • translateL2 (u+v) t = K t • translateL2 u t + K t • translateL2 v t := by
      change K t • (Lp.compMeasurePreservingₗᵢ ℂ (rightTranslate t) _ (u+v)) = _
      simp only [map_add, smul_add]
      rfl
    change (∫ t, K t • translateL2 (u+v) t) = F u + F v
    simp_rw [h]
    exact integral_add (translationIntegral_le K hK u).1 (translationIntegral_le K hK v).1
  · intro c u
    have h (t : ℝ) : K t • translateL2 (c • u) t = c • (K t • translateL2 u t) := by
      change K t • (Lp.compMeasurePreservingₗᵢ ℂ (rightTranslate t) _ (c • u)) = _
      rw [map_smul]
      exact smul_comm _ _ _
    change (∫ t, K t • translateL2 (c • u) t) = c • F u
    simp_rw [h]
    exact integral_smul _ _

theorem convolveOperator_ae (K : ℝ → ℂ) (hK : Integrable K) (u : ComplexL2) :
    (fun x => convolveOperator K hK u x) =ᵐ[volume] conv K u := by
  change (fun x => (∫ t, K t • translateL2 u t) x) =ᵐ[volume] conv K u
  rw [translationIntegral_eq_toLp K hK u]
  exact (young K u hK (Lp.memLp u)).1.coeFn_toLp

theorem lineMultiplier_eq_convolve (K w : ℝ → ℂ) (hK : Integrable K)
    (hw : Measurable w) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C)
    (hFourier : 𝓕 K = w) :
    lineMultiplier w hw C hC₀ hC = convolveOperator K hK := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let A : ComplexL2 →L[ℂ] ComplexL2 := mulOperator w hw C hC₀ hC
  let S := lineMultiplier w hw C hC₀ hC
  let T := convolveOperator K hK
  let P := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  have hD : DenseRange P := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have h : S ∘ P = T ∘ P := by
    funext v
    let V := P v
    have hVL : V = (v.memLp 2 two_ne_zero).toLp _ :=
      (SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := v)).trans (v.toLp_of_ne_zero two_ne_zero)
    have hV : (V : ℝ → ℂ) =ᵐ[volume] fun x => v x := by
      rw [hVL]
      exact (v.memLp 2 two_ne_zero).coeFn_toLp
    have hconv := (young K (fun x => v x) hK (v.memLp 2 two_ne_zero)).1
    have hI : Integrable (conv K (fun x => v x)) :=
      hK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) v.integrable
    have hT : T V = hconv.toLp _ := by
      apply Lp.ext
      have he : conv K (V:ℝ→ℂ) = conv K (fun x => v x) :=
        convolution_congr (ContinuousLinearMap.mul ℂ ℂ) Filter.EventuallyEq.rfl hV
      have hAE : conv K V =ᵐ[volume] conv K (fun x => v x) :=
        Filter.Eventually.of_forall (congrFun he)
      exact (convolveOperator_ae K hK V).trans (hAE.trans hconv.coeFn_toLp.symm)
    have hVFourier : (fun x => F V x) =ᵐ[volume] 𝓕 (fun x => v x) := by
      rw [hVL]
      exact (forward_fourier_ae_L2 v.integrable (v.memLp 2 two_ne_zero)).symm
    change S V = T V
    apply F.injective
    change F (F.symm (A (F V))) = F (T V)
    rw [F.apply_symm_apply, hT]
    apply Lp.ext
    filter_upwards [mulOperator_coeff w hw C hC₀ hC (F V), hVFourier,
      forward_fourier_ae_L2 hI hconv] with x h₁ h₂ h₃
    change A (F V) x = F (hconv.toLp _) x
    change 𝓕 (conv K (fun x => v x)) x = F (hconv.toLp _) x at h₃
    rw [h₁, h₂, ← h₃, ← hFourier]
    exact (Real.fourier_mul_convolution_eq hK v.integrable x).symm
  have hEq := hD.equalizer S.continuous T.continuous h
  exact DFunLike.ext' hEq

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
