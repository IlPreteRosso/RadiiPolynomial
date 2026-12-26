import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
Read the (L^1) inverse Fourier integral as an (L^2) function when its
input is in both spaces. Pairing against smooth compact tests avoids
an implicit identification of two Fourier-transform instances.
-/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped FourierTransform ENNReal SchwartzMap TemperedDistribution RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

abbrev ComplexL2 := Lp ℂ 2 (volume : Measure ℝ)

def rightTranslate (t : ℝ) : C(ℝ, ℝ) := ⟨fun x => x-t, by fun_prop⟩

theorem rightTranslate_continuous : Continuous rightTranslate := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
  fun_prop

def leftTranslate (t : ℝ) : C(ℝ, ℝ) := ⟨fun x => t-x, by fun_prop⟩

theorem leftTranslate_continuous : Continuous leftTranslate := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => p.1 - p.2)
  fun_prop

private theorem rightTranslate_preserving (t : ℝ) :
    MeasurePreserving (rightTranslate t) volume volume := by
  change MeasurePreserving (fun x : ℝ => x - t) volume volume
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)

def translateL2 (g : ComplexL2) (t : ℝ) : ComplexL2 :=
  Lp.compMeasurePreserving (rightTranslate t) (rightTranslate_preserving t) g

theorem translateL2_continuous (g : ComplexL2) : Continuous (translateL2 g) :=
  continuous_const.compMeasurePreservingLp rightTranslate_continuous
    rightTranslate_preserving (by simp)

theorem translateL2_norm (g : ComplexL2) (t : ℝ) : ‖translateL2 g t‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g _

/-- The Bochner integral of weighted (L^2) translations exists and has the
same norm-one Young estimate on the quotient carrier. -/
theorem translationIntegral_le (f : ℝ → ℂ) (hf : Integrable f) (g : ComplexL2) :
    Integrable (fun t => f t • translateL2 g t) ∧
      ‖∫ t, f t • translateL2 g t‖ ≤ (∫ t, ‖f t‖)*‖g‖ := by
  have hn (t : ℝ) : ‖f t • translateL2 g t‖ = ‖f t‖*‖g‖ := by
    rw [norm_smul, translateL2_norm]
  constructor
  · exact (hf.norm.mul_const ‖g‖).mono'
      (hf.aestronglyMeasurable.smul (translateL2_continuous g).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => (hn t).le)
  · calc
      _ ≤ ∫ t, ‖f t • translateL2 g t‖ := norm_integral_le_integral_norm _
      _ = _ := by simp_rw [hn, integral_mul_const]

theorem continuous_conv_of_memLp_two (f g : ℝ → ℂ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Continuous (conv f g) := by
  let F : ComplexL2 := hf.toLp f
  let G : ComplexL2 := hg.toLp g
  let Tg := fun x : ℝ => Lp.compMeasurePreserving (leftTranslate x)
    (volume.measurePreserving_sub_left x) G
  have hTg : Continuous Tg :=
    continuous_const.compMeasurePreservingLp leftTranslate_continuous
      (fun x => volume.measurePreserving_sub_left x) (by simp)
  let P : ComplexL2 →L[ℂ] ComplexL2 →L[ℂ] ℂ := (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
  have he (x : ℝ) : conv f g x = P F (Tg x) := by
    rw [show P F (Tg x) = ∫ t, F t * (Tg x) t from lpPairing_eq_integral (ContinuousLinearMap.mul ℂ ℂ) F (Tg x)]
    change (∫ t, f t * g (x-t)) = _
    apply integral_congr_ae
    have hG := (Lp.coeFn_compMeasurePreserving G (volume.measurePreserving_sub_left x)).trans
      ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    filter_upwards [hf.coeFn_toLp, hG] with t ht ht'
    rw [ht]
    change f t * g (x-t) = f t * (Lp.compMeasurePreserving (fun t : ℝ => x-t) (volume.measurePreserving_sub_left x) G) t
    rw [ht']
    rfl
  rw [show conv f g = (fun x => P F (Tg x)) from funext he]
  exact (P F).continuous.comp hTg

private theorem continuous_inverse_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf

private theorem inverse_pairing {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (𝓕⁻ f x) * g x) = ∫ y, f y * 𝓕⁻ g y := by
  have hs : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply]
    rw [real_inner_comm]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := -innerₗ ℝ)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar (by fun_prop) hf hg
  rw [hs] at h
  exact h

/-- The classical inverse Fourier integral agrees almost everywhere with
the (L^2) isometry on their common (L^1 \cap L^2) domain. -/
theorem inverse_fourier_ae_L2 {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) : 𝓕⁻ f =ᵐ[volume] ⇑(𝓕⁻ (hf₂.toLp f) : ComplexL2) := by
  let F : ComplexL2 := hf₂.toLp f
  let H : ComplexL2 := 𝓕⁻ F
  apply ae_eq_of_integral_contDiff_smul_eq
    (continuous_inverse_of_integrable hf).locallyIntegrable
    ((Lp.memLp H).locallyIntegrable (by norm_num))
  intro v hv hvc
  have hv₁ : HasCompactSupport (Complex.ofRealCLM ∘ v) := hvc.comp_left rfl
  have hv₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ v) := Complex.ofRealCLM.contDiff.comp hv
  let V : 𝓢(ℝ, ℂ) := hv₁.toSchwartzMap hv₂
  have hp := congrArg (fun T : 𝓢'(ℝ, ℂ) => T V) (Lp.fourierInv_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at hp
  have hflip := inverse_pairing hf V.integrable
  calc
    _ = ∫ x, (𝓕⁻ f x) * V x := by
      apply integral_congr_ae
      filter_upwards with x
      change (v x : ℂ) * (𝓕⁻ f x) = _
      exact mul_comm _ _
    _ = ∫ y, f y * 𝓕⁻ (V : ℝ → ℂ) y := hflip
    _ = ∫ y, (𝓕⁻ V : 𝓢(ℝ, ℂ)) y * F y := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with y hy
      rw [show F y = f y from hy, mul_comm]
      change (𝓕⁻ (V : ℝ → ℂ)) y * f y = ((𝓕⁻ V : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y * f y
      rw [SchwartzMap.fourierInv_coe]
    _ = ∫ x, v x • H x := hp

theorem inverse_fourier_memLp_two {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) : MemLp (𝓕⁻ f) 2 volume :=
  (Lp.memLp (𝓕⁻ (hf₂.toLp f) : ComplexL2)).ae_eq (inverse_fourier_ae_L2 hf hf₂).symm

/-- For integrable square-integrable spectra, the Fourier transform of the
pointwise product of the two physical inverse transforms is their actual
real-line convolution. -/
theorem fourier_inverse_product {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    𝓕 (𝓕⁻ f * 𝓕⁻ g) = conv f g := by
  have hh : 𝓕⁻ (conv f g) = 𝓕⁻ f * 𝓕⁻ g := by
    funext x
    simpa only [Real.fourierInv_eq_fourier_neg, Pi.mul_apply] using
      Real.fourier_mul_convolution_eq hf hg (-x)
  have hprod : Integrable (𝓕⁻ f * 𝓕⁻ g) :=
    (inverse_fourier_memLp_two hf hf₂).integrable_mul (inverse_fourier_memLp_two hg hg₂)
  have hInv : Integrable (𝓕⁻ (conv f g)) := hh.symm ▸ hprod
  have hFt : Integrable (𝓕 (conv f g)) := by
    have hEq : (fun x => 𝓕⁻ (conv f g) (-x)) = 𝓕 (conv f g) := by
      funext x
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    exact hEq ▸ hInv.comp_neg
  rw [← hh]
  exact (continuous_conv_of_memLp_two f g hf₂ hg₂).fourier_fourierInv_eq
    (hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg) hFt

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
