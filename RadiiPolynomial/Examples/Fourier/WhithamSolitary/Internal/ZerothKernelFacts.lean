import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ZerothLocalization
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelData

noncomputable section
open MeasureTheory Complex Set
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def zerothAngular (m : GraphModel) (ξ : ℝ) : ℂ :=
  zerothStripSymbol m ((2*Real.pi*ξ : ℝ) : ℂ)

theorem zerothAngular_formula (m : GraphModel) (hm : 0 ≤ m.surfaceTension) (ξ : ℝ) :
    zerothAngular m ξ =
      (((whithamSymbol m.surfaceTension (2*Real.pi*ξ) : ℂ) - m.speed) *
        (RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ : ℂ))⁻¹ := by
  change ((dispersionRoot m.surfaceTension ((2*Real.pi*ξ:ℝ):ℂ)-(m.speed:ℂ)) *
    (1+(m.lift:ℂ)*((2*Real.pi*ξ:ℝ):ℂ)^2))⁻¹ = _
  rw [dispersionRoot_ofReal hm]
  simp [RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow]

private theorem zeroth_ordinary_continuous (m : GraphModel)
    (hA : ∀ z : ℂ, z.im=0 → AnalyticAt ℂ (zerothStripSymbol m) z) :
    Continuous (zerothAngular m) := by
  apply continuous_iff_continuousAt.2
  intro x
  let F := fun ξ : ℝ => ((2*Real.pi*ξ : ℝ) : ℂ)
  have hF : Continuous F := by unfold F; fun_prop
  have h : ContinuousAt (zerothStripSymbol m) (F x) := (hA _ (by simp [F])).continuousAt
  exact h.comp hF.continuousAt

private theorem zeroth_ordinary_even (m : GraphModel) (hm : 0 ≤ m.surfaceTension) :
    Function.Even (zerothAngular m) := by
  intro x
  rw [zerothAngular_formula m hm,zerothAngular_formula m hm]
  simp [RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift,mul_neg,whithamSymbol_neg]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
