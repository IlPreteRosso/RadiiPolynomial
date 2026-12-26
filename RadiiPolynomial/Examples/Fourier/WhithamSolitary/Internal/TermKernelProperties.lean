import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RegularizedTerms
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ZerothKernelFacts

noncomputable section
open MeasureTheory Complex
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def angularTerm (m : GraphModel) (k : CenterTerm) (x : ℝ) : ℂ :=
  termSymbol m k ((2*Real.pi*x : ℝ) : ℂ)

def angularSmoothed (m : GraphModel) (k : CenterTerm) (x : ℝ) : ℂ :=
  regularizedTerm m k ((2*Real.pi*x : ℝ) : ℂ)

theorem termKernel_readback (m : GraphModel) (k : CenterTerm) :
    termKernel m k = 𝓕⁻ (angularSmoothed m k) := rfl

structure TermFamily (m : GraphModel) (a : ℝ) where
  height_pos : 0 < a
  analytic : ∀ k z, |Complex.im z|≤a → AnalyticAt ℂ (termSymbol m k) z
  bounded : ∀ k z, |Complex.im z|≤a → ‖termSymbol m k z‖ ≤ 1200
  tail : ∀ k, k ≠ .zero → ∀ z, |Complex.im z|≤a →
    8≤|Complex.re z| → ‖termSymbol m k z‖≤8/Real.sqrt |Complex.re z|
  zero_integrable : Integrable (angularSmoothed m .zero)
  kernelConstant : CenterTerm → ℝ
  kernelConstant_nonneg : ∀ k, 0 ≤ kernelConstant k
  decay : ∀ k t, ‖termKernel m k t‖ ≤ kernelConstant k*Real.exp (-a*|t|)

namespace TermFamily

variable {m : GraphModel} {a : ℝ} (P : TermFamily m a)
include P

theorem continuous_angularTerm (k : CenterTerm) : Continuous (angularTerm m k) := by
  apply continuous_iff_continuousAt.2
  intro x
  have h : Continuous (fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ)) := by fun_prop
  exact (P.analytic k _ (by simpa using P.height_pos.le)).continuousAt.comp h.continuousAt

omit P a in
theorem smooth_form {k : CenterTerm} (hk : k ≠ .zero) :
    regularizedTerm m k = smoothSymbol (termSymbol m k) := by
  cases k
  · contradiction
  · rfl
  · rfl

theorem continuous_angularSmoothed (k : CenterTerm) : Continuous (angularSmoothed m k) := by
  by_cases h : k = .zero
  · subst k; exact P.continuous_angularTerm .zero
  unfold angularSmoothed
  rw [smooth_form h]
  have hC : Continuous (fun x : ℝ => Complex.exp ((-(1/10^22 : ℝ) : ℂ)*((2*Real.pi*x:ℝ):ℂ)^2)) := by
    fun_prop
  exact hC.mul (P.continuous_angularTerm k)

theorem norm_angularTerm (k : CenterTerm) (x : ℝ) : ‖angularTerm m k x‖ ≤ 1200 :=
  P.bounded k _ (by simpa using P.height_pos.le)

theorem error (k : CenterTerm) (x : ℝ) :
    ‖angularTerm m k x-angularSmoothed m k x‖ ≤ if k=.zero then 0 else 1/800 := by
  by_cases hk : k = .zero
  · subst k; change ‖angularTerm m .zero x-angularTerm m .zero x‖ ≤ 0; simp
  · rw [ite_eq_right hk]
    unfold angularTerm angularSmoothed
    rw [smooth_form hk]
    apply real_symbol_smoothing_error
    · intro y; exact P.bounded k y (by simpa using P.height_pos.le)
    · intro y hy; exact P.tail k hk y (by simpa using P.height_pos.le) (by simpa using hy)

theorem norm_angularSmoothed (k : CenterTerm) (x : ℝ) : ‖angularSmoothed m k x‖ ≤ 1201 := by
  have h := P.error k x
  have hd : (if k=.zero then (0:ℝ) else 1/800) ≤ 1 := by split_ifs <;> norm_num
  calc
    _ = ‖angularTerm m k x - (angularTerm m k x-angularSmoothed m k x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖angularTerm m k x‖ + ‖angularTerm m k x-angularSmoothed m k x‖ := norm_sub_le _ _
    _ ≤ 1201 := (add_le_add (P.norm_angularTerm k x) (h.trans hd)).trans (by norm_num)

theorem integrable_angularSmoothed (k : CenterTerm) : Integrable (angularSmoothed m k) := by
  by_cases hk : k = .zero
  · subst k; exact P.zero_integrable
  apply (gaussianEnvelope_integrable_and_mass.1.comp_mul_left'
    (show (2*Real.pi:ℝ) ≠ 0 by positivity)).mono' (P.continuous_angularSmoothed k).aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun x => ?_)
  unfold angularSmoothed
  rw [smooth_form hk]
  exact smoothSymbol_envelope _ (by norm_num)
    (P.bounded k _ (by simpa using P.height_pos.le))
    (fun h => P.tail k hk _ (by simpa using P.height_pos.le) h)

theorem termKernel_properties (k : CenterTerm) :
    Continuous (termKernel m k) ∧ Integrable (termKernel m k) ∧
      𝓕 (termKernel m k) = angularSmoothed m k := by
  rw [termKernel_readback]
  have hI := P.integrable_angularSmoothed k
  have hK : Continuous (𝓕⁻ (angularSmoothed m k)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hI
  have hE (x : ℝ) := P.decay k x
  simp_rw [termKernel_readback] at hE
  have hKI : Integrable (𝓕⁻ (angularSmoothed m k)) :=
    ((exp_abs_integrals P.height_pos).1.const_mul _).mono' hK.aestronglyMeasurable
      (Filter.Eventually.of_forall hE)
  have hF : Integrable (𝓕 (angularSmoothed m k)) := by
    have h := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hKI
    simpa [Function.comp_def,Real.fourierInv_eq_fourier_neg] using h
  exact ⟨hK,hKI,(P.continuous_angularSmoothed k).fourier_fourierInv_eq hI hF⟩

end TermFamily

private theorem gravity_zero_integrable : Integrable (angularSmoothed gravityModel .zero) :=
  ((reciprocal_integrable (400/3)).comp_mul_left'
    (show (2*Real.pi:ℝ) ≠ 0 by positivity)).mono'
      (by
        have h : Continuous (angularSmoothed gravityModel .zero) := by
          apply continuous_iff_continuousAt.2
          intro x
          have hc : Continuous (fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ)) := by fun_prop
          change ContinuousAt
            (zerothStripSymbol gravityModel ∘ (fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ))) x
          exact (gravity_localizationSymbols_analytic (z:=((2*Real.pi*x:ℝ):ℂ))
            (by norm_num)).1.continuousAt.comp
              (f:=fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ)) (x:=x) hc.continuousAt
        exact h.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        simpa [angularSmoothed, regularizedTerm, reciprocalEnvelope, div_eq_mul_inv]
          using gravity_zeroth_symbol_norm (z:=((2*Real.pi*x:ℝ):ℂ)) (by norm_num))

private theorem capillary_zero_integrable : Integrable (angularSmoothed capillaryModel .zero) :=
  ((reciprocal_integrable (80/3)).comp_mul_left'
    (show (2*Real.pi:ℝ) ≠ 0 by positivity)).mono'
      (by
        have h : Continuous (angularSmoothed capillaryModel .zero) := by
          apply continuous_iff_continuousAt.2
          intro x
          have hc : Continuous (fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ)) := by fun_prop
          change ContinuousAt
            (zerothStripSymbol capillaryModel ∘ (fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ))) x
          exact (capillary_localizationSymbols_analytic (z:=((2*Real.pi*x:ℝ):ℂ))
            (by norm_num)).1.continuousAt.comp
              (f:=fun t : ℝ => ((2*Real.pi*t:ℝ):ℂ)) (x:=x) hc.continuousAt
        exact h.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        simpa [angularSmoothed, regularizedTerm, reciprocalEnvelope, div_eq_mul_inv]
          using capillary_zeroth_symbol_norm (z:=((2*Real.pi*x:ℝ):ℂ)) (by norm_num))

def gravityTermFamily : TermFamily gravityModel (1/2) where
  height_pos := by norm_num
  analytic := fun k z hz => by
    have h := gravity_localizationSymbols_analytic hz
    cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  bounded := fun k z hz => by
    cases k
    · exact (gravity_zeroth_symbol_norm hz).trans ((div_le_self (by norm_num)
        (by linarith [sq_nonneg z.re])).trans (by norm_num))
    · exact gravity_first_uniform hz
    · exact gravity_second_uniform hz
  tail := fun k hk z hz ht => by
    cases k
    · contradiction
    · exact gravity_first_tail hz ht
    · exact gravity_second_tail hz ht
  zero_integrable := gravity_zero_integrable
  kernelConstant := gravityKernelConstant
  kernelConstant_nonneg := fun k => by cases k <;> norm_num [gravityKernelConstant]
  decay := gravity_termKernel_decay

def capillaryTermFamily : TermFamily capillaryModel (1/4) where
  height_pos := by norm_num
  analytic := fun k z hz => by
    have h := capillary_localizationSymbols_analytic hz
    cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  bounded := fun k z hz => by
    cases k
    · exact (capillary_zeroth_symbol_norm hz).trans ((div_le_self (by norm_num)
        (by linarith [sq_nonneg z.re])).trans (by norm_num))
    · exact capillary_first_uniform hz
    · exact capillary_second_uniform hz
  tail := fun k hk z hz ht => by
    cases k
    · contradiction
    · exact capillary_first_tail hz ht
    · exact capillary_second_tail hz ht
  zero_integrable := capillary_zero_integrable
  kernelConstant := capillaryKernelConstant
  kernelConstant_nonneg := fun k => by cases k <;> norm_num [capillaryKernelConstant]
  decay := capillary_termKernel_decay

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
