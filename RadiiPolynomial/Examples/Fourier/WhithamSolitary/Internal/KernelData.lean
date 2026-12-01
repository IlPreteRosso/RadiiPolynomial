import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryKernel
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialNorm
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FourierProduct

noncomputable section
open MeasureTheory Complex
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def angularSymbol (m : GraphModel) (ξ : ℝ) : ℂ :=
  residualStripSymbol m ((2*Real.pi*ξ : ℝ) : ℂ)

theorem angularSymbol_eq (m : GraphModel) (hT : 0 ≤ m.surfaceTension) (ξ : ℝ) :
    angularSymbol m ξ = (whithamSymbol m.surfaceTension (2*Real.pi*ξ) : ℂ)/(lift m.lift ξ : ℂ) := by
  change dispersionRoot m.surfaceTension ((2*Real.pi*ξ : ℝ) : ℂ) /
    (1+(m.lift : ℂ)*((2*Real.pi*ξ : ℝ) : ℂ)^2) = _
  rw [dispersionRoot_ofReal hT]
  simp [RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]

structure ResidualKernelData (m : GraphModel) (a C : ℝ) where
  kernel : ℝ → ℂ
  continuous : Continuous kernel
  even : Function.Even kernel
  integrable : Integrable kernel
  squareIntegrable : MemLp kernel 2 volume
  fourier : 𝓕 kernel = angularSymbol m
  bound : ∀ t, ‖kernel t‖ ≤ C*Real.exp (-a*|t|)

theorem angular_integrable_of_envelope (m : GraphModel) {b : ℝ → ℝ}
    (hb : Integrable b)
    (hC : Continuous (angularSymbol m))
    (h : ∀ x : ℝ, ‖residualStripSymbol m (x : ℂ)‖ ≤ b x) :
    Integrable (angularSymbol m) :=
  (hb.comp_mul_left' (show (2*Real.pi : ℝ) ≠ 0 by positivity)).mono' hC.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h (2*Real.pi*x))

private theorem ordinary_continuous (m : GraphModel)
    (h : ∀ z : ℂ, z.im = 0 → AnalyticAt ℂ (residualStripSymbol m) z) :
    Continuous (angularSymbol m) := by
  apply continuous_iff_continuousAt.2
  intro x
  let F := fun y : ℝ => ((2*Real.pi*y : ℝ) : ℂ)
  have hx : (F x).im = 0 := by simp [F]
  have hF : Continuous F := by unfold F; fun_prop
  have hD : ContinuousAt (residualStripSymbol m) (F x) := (h _ hx).continuousAt
  exact hD.comp hF.continuousAt

def kernelDataOfDecay (m : GraphModel) {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hA : Continuous (angularSymbol m)) (hI : Integrable (angularSymbol m)) (hE : Function.Even (angularSymbol m))
    (hB : ∀ t, ‖inverseKernel (residualStripSymbol m) t‖ ≤ C*Real.exp (-a*|t|)) :
    ResidualKernelData m a C := by
  let K := inverseKernel (residualStripSymbol m)
  have hK : K = 𝓕⁻ (angularSymbol m) := rfl
  have hCont : Continuous K := by
    rw [hK]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hI
  have hKI : Integrable K :=
    ((exp_abs_integrals ha).1.const_mul C).mono' hCont.aestronglyMeasurable
      (Filter.Eventually.of_forall hB)
  have hK₂ : MemLp K 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).2
    apply ((exp_abs_integrals (a := 2*a) (by positivity)).1.const_mul (C^2)).mono'
      (hCont.aestronglyMeasurable.norm.pow 2)
    apply Filter.Eventually.of_forall
    intro x
    change ‖‖K x‖^2‖ ≤ C^2*Real.exp (-(2*a)*|x|)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2).trans_eq ?_
    rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
    congr 2
    ring
  refine ⟨K,hCont,?_,hKI,hK₂,?_,hB⟩
  · intro x
    have he : (fun y => angularSymbol m (-y)) = angularSymbol m := funext hE
    rw [hK]
    calc
      _ = 𝓕 (angularSymbol m) x := by rw [Real.fourierInv_eq_fourier_neg,neg_neg]
      _ = _ := by rw [Real.fourierInv_eq_fourier_comp_neg,he]
  · have he : (fun y => angularSymbol m (-y)) = angularSymbol m := funext hE
    have hk : K = 𝓕 (angularSymbol m) := by rw [hK,Real.fourierInv_eq_fourier_comp_neg,he]
    rw [hK]
    exact hA.fourier_fourierInv_eq hI (by rw [← hk]; exact hKI)

def gravityKernel : ResidualKernelData gravityModel (1/2) 4 := by
  have hC : Continuous (angularSymbol gravityModel) :=
    ordinary_continuous _ (fun _ h => gravity_residualStripSymbol_analytic (by rw [h,abs_zero]; norm_num))
  have hI : Integrable (angularSymbol gravityModel) :=
    angular_integrable_of_envelope gravityModel (reciprocal_integrable 8) hC
      (fun x => by simpa [reciprocalEnvelope,div_eq_mul_inv] using
        gravity_residual_symbol_norm (z := (x : ℂ)) (by simp))
  apply kernelDataOfDecay _ (by norm_num) (by norm_num) hC hI ?_ gravity_residual_kernel_decay
  intro x
  simpa [angularSymbol,mul_neg] using (residual_even gravityModel (by norm_num [gravityModel])) (2*Real.pi*x)

def capillaryKernel : ResidualKernelData capillaryModel (1/4) 6 := by
  have hC : Continuous (angularSymbol capillaryModel) :=
    ordinary_continuous _ (fun _ h => capillary_residualStripSymbol_analytic (by rw [h,abs_zero]; norm_num))
  have hI : Integrable (angularSymbol capillaryModel) :=
    angular_integrable_of_envelope capillaryModel integrable_capillaryEnvelope hC
      (fun x => by rw [capillaryEnvelope_eq]; simpa using
        capillary_residual_symbol_norm (z := (x : ℂ)) (by simp))
  apply kernelDataOfDecay _ (by norm_num) (by norm_num) hC hI ?_ capillary_residual_kernel_decay
  intro x
  simpa [angularSymbol,mul_neg] using capillary_residual_even (2*Real.pi*x)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
