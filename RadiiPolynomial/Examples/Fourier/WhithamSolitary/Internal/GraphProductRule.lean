import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.InverseCalculus
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ProfileReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young

noncomputable section
open MeasureTheory Set Complex
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem integrable_cell_indicator {d : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable ((Ioo (-d) d).indicator f) :=
  (integrable_indicator_iff measurableSet_Ioo).2
    (hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private theorem fourier_linear_complex (c s : ℂ) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => c*f x+s*g x) ξ = c*𝓕 f ξ+s*𝓕 g ξ := by
  let P := fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I)
  let F := fun x => P x*f x
  let G := fun x => P x*g x
  have hP : Continuous P := by unfold P; fun_prop
  have hn (x : ℝ) : ‖P x‖ = 1 := by simp [P,Complex.norm_exp,Complex.mul_re]
  have hF : Integrable F := hf.bdd_mul (c:=1) hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hn x).le)
  have hG : Integrable G := hg.bdd_mul (c:=1) hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hn x).le)
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  change (∫ x, P x*(c*f x+s*g x)) = c*(∫ x, F x)+s*(∫ x, G x)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hF.const_mul _) (hG.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold F G
  ring

theorem inverse_fourier_sub_smul (b : ℂ) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) :
    𝓕⁻ (fun x => f x - b*g x) = fun x => 𝓕⁻ f x - b*𝓕⁻ g x := by
  funext x
  simp only [Real.fourierInv_eq_fourier_neg]
  simpa only [one_mul,neg_mul,sub_eq_add_neg] using
    fourier_linear_complex 1 (-b) hf hg (-x)

def graphCenterProduct (m : GraphModel) (p : WaveData) (u u' u'' : ℝ → ℂ) : ℝ → ℂ :=
  (Ioo (-(p.halfWidth : ℝ)) p.halfWidth).indicator
    (fun x => (derivativeProfile m p .zero x : ℂ)*u x +
      (derivativeProfile m p .first x : ℂ)*u' x +
      (derivativeProfile m p .second x : ℂ)*(u x-(m.lift:ℂ)*u'' x))

theorem graphCenterProduct_continuous_inside (m : GraphModel) (p : WaveData)
    {u u' u'' : ℝ → ℂ} (hU : Continuous u) (hD : Continuous u') (hDD : Continuous u'') :
    Continuous (fun x => (derivativeProfile m p .zero x : ℂ)*u x +
      (derivativeProfile m p .first x : ℂ)*u' x +
      (derivativeProfile m p .second x : ℂ)*(u x-(m.lift:ℂ)*u'' x)) := by
  simp only [derivativeProfile]
  unfold centerSecond centerSlope interiorCenter cosineTable cosineSlope
  fun_prop

theorem fourier_graphCenterProduct (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) {u u' u'' : ℝ → ℂ}
    (h₁ : ∀ x, HasDerivAt u (u' x) x) (h₂ : ∀ x, HasDerivAt u' (u'' x) x)
    (h₃ : Continuous u'') (ξ : ℝ) :
    𝓕 (graphCenterProduct m p u u' u'') ξ =
      2*(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ : ℂ)*
        𝓕 (fun x => (p.center x : ℂ)*u x) ξ := by
  let d : ℝ := p.halfWidth
  let I := Ioo (-d) d
  let f := fun x => (interiorCenter p x : ℂ)*u x
  let g := fun x => (centerSecond p x : ℂ)*u x+2*(centerSlope p x : ℂ)*u' x+
        (interiorCenter p x : ℂ)*u'' x
  have hc₁ : Continuous u := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have hc₂ : Continuous u' := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  have hF : Continuous f := by
    unfold f interiorCenter cosineTable
    fun_prop
  have hG : Continuous g := by
    unfold g centerSecond centerSlope interiorCenter cosineTable cosineSlope
    fun_prop
  have he : graphCenterProduct m p u u' u'' = fun x =>
      2*(I.indicator f x)+(-2*(m.lift:ℂ))*(I.indicator g x) := by
    funext x
    by_cases hx : x ∈ I
    · simp only [graphCenterProduct,show Ioo (-(p.halfWidth:ℝ)) p.halfWidth=I from rfl,
        indicator_of_mem hx,derivativeProfile,f,g]
      push_cast
      ring
    · simp [graphCenterProduct,show Ioo (-(p.halfWidth:ℝ)) p.halfWidth=I from rfl,hx]
  have hf : I.indicator f = fun x => (p.center x : ℂ)*u x := by
    funext x
    by_cases hx : x ∈ I
    · simp [I,d,f,WaveData.center,zeroExtension,interiorCenter,show x ∈ Ioo (-(p.halfWidth:ℝ)) p.halfWidth from hx]
    · simp [I,d,f,WaveData.center,zeroExtension,show x ∉ Ioo (-(p.halfWidth:ℝ)) p.halfWidth from hx]
  have hh : 𝓕 (I.indicator g) ξ = -((frequency ξ : ℂ)^2)*𝓕 (I.indicator f) ξ :=
    second_fourier_center_mul p hd hp h₁ h₂ h₃ ξ
  rw [he, fourier_linear_complex _ _ (integrable_cell_indicator hF) (integrable_cell_indicator hG),
    hh,hf]
  unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift frequency
  push_cast
  ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
