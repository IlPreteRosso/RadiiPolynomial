import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GaussianContour
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeMomentData

noncomputable section
open MeasureTheory Complex
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def termSymbol (m : GraphModel) : CenterTerm → ℂ → ℂ
  | .zero => zerothStripSymbol m
  | .first => firstStripSymbol m
  | .second => secondStripSymbol m

def regularizedTerm (m : GraphModel) : CenterTerm → ℂ → ℂ
  | .zero => zerothStripSymbol m
  | .first => smoothSymbol (firstStripSymbol m)
  | .second => smoothSymbol (secondStripSymbol m)

def termKernel (m : GraphModel) (k : CenterTerm) : ℝ → ℂ :=
  inverseKernel (regularizedTerm m k)

def termParity : CenterTerm → ℂ
  | .first => -1
  | _ => 1

private theorem termSymbol_parity (m : GraphModel) (hm : 0 ≤ m.surfaceTension)
    (k : CenterTerm) (x : ℝ) :
    termSymbol m k ((-x : ℝ):ℂ) = termParity k * termSymbol m k x := by
  have hZ : zerothStripSymbol m ((-x : ℝ):ℂ) = zerothStripSymbol m x := by
    change ((dispersionRoot m.surfaceTension ((-x:ℝ):ℂ)-(m.speed:ℂ)) *
      (1+(m.lift:ℂ)*((-x:ℝ):ℂ)^2))⁻¹ =
      ((dispersionRoot m.surfaceTension (x:ℂ)-(m.speed:ℂ)) *
      (1+(m.lift:ℂ)*(x:ℂ)^2))⁻¹
    rw [dispersionRoot_ofReal hm,dispersionRoot_ofReal hm,whithamSymbol_neg,Complex.ofReal_neg,neg_sq]
  cases k
  · change zerothStripSymbol m ((-x : ℝ):ℂ) = 1*zerothStripSymbol m x
    rwa [one_mul]
  · change Complex.I*((-x : ℝ):ℂ)*zerothStripSymbol m ((-x : ℝ):ℂ) =
      (-1)*(Complex.I*x*zerothStripSymbol m x)
    rw [hZ,Complex.ofReal_neg]
    ring
  · change secondStripSymbol m ((-x : ℝ):ℂ) = 1*secondStripSymbol m x
    unfold secondStripSymbol
    rw [dispersionRoot_ofReal hm,dispersionRoot_ofReal hm,whithamSymbol_neg,one_mul]

theorem regularizedTerm_parity (m : GraphModel) (hm : 0 ≤ m.surfaceTension)
    (k : CenterTerm) (x : ℝ) :
    regularizedTerm m k ((-x : ℝ):ℂ) = termParity k * regularizedTerm m k x := by
  have h := termSymbol_parity m hm k x
  have hS (g : ℂ → ℂ) (c : ℂ) (hg : g ((-x : ℝ):ℂ) = c*g x) :
      smoothSymbol g ((-x : ℝ):ℂ) = c*smoothSymbol g x := by
    unfold smoothSymbol
    rw [hg,Complex.ofReal_neg,neg_sq]
    ring
  cases k
  · exact h
  · exact hS _ _ h
  · exact hS _ _ h

private theorem smoothed_decay_of_actual_envelope (m : GraphModel) (hm : 0 ≤ m.surfaceTension)
    {k : CenterTerm} (hk : k ≠ .zero) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hA : ∀ z : ℂ, |z.im|≤a → AnalyticAt ℂ (termSymbol m k) z)
    (hC : ∀ z : ℂ, |z.im|≤a → ‖termSymbol m k z‖ ≤ 1200)
    (hD : ∀ z : ℂ, |z.im|≤a → 8 ≤ |z.re| → ‖termSymbol m k z‖ ≤ 8/Real.sqrt |z.re|)
    (t : ℝ) :
    ‖termKernel m k t‖ ≤ (5*10^6)*Real.exp (-a*|t|) := by
  have he : regularizedTerm m k = smoothSymbol (termSymbol m k) := by
    cases k
    · contradiction
    · rfl
    · rfl
  apply kernel_of_parity_envelope ha (regularizedTerm m k)
    (fun z hz => by rw [he]; exact analytic_smoothSymbol (hA z hz))
    (termParity k) (by cases k <;> norm_num [termParity]) (regularizedTerm_parity m hm k)
    gaussianEnvelope gaussianEnvelope_integrable_and_mass.1 gaussianEnvelope_integrable_and_mass.2
    gaussianEnvelope_even gaussianEnvelope_atTop
  intro z hz
  rw [he]
  exact smoothSymbol_envelope _ (hz.trans ha') (hC z hz) (hD z hz)

def gravityKernelConstant : CenterTerm → ℝ
  | .zero => 200/3
  | _ => 5*10^6

def capillaryKernelConstant : CenterTerm → ℝ
  | .zero => 40/3
  | _ => 5*10^6

theorem gravity_termKernel_decay (k : CenterTerm) (t : ℝ) :
    ‖termKernel gravityModel k t‖ ≤ gravityKernelConstant k*Real.exp (-(1/2)*|t|) := by
  cases k
  · exact gravity_zeroth_kernel_decay t
  · exact smoothed_decay_of_actual_envelope gravityModel (by norm_num [gravityModel]) (k:=.first) (a:=1/2)
      (by decide) (by norm_num) (by norm_num)
      (fun z hz => (gravity_localizationSymbols_analytic hz).2.1)
      (fun z hz => gravity_first_uniform hz) (fun z hz h => gravity_first_tail hz h) t
  · exact smoothed_decay_of_actual_envelope gravityModel (by norm_num [gravityModel]) (k:=.second) (a:=1/2)
      (by decide) (by norm_num) (by norm_num)
      (fun z hz => (gravity_localizationSymbols_analytic hz).2.2)
      (fun z hz => gravity_second_uniform hz) (fun z hz h => gravity_second_tail hz h) t

theorem capillary_termKernel_decay (k : CenterTerm) (t : ℝ) :
    ‖termKernel capillaryModel k t‖ ≤ capillaryKernelConstant k*Real.exp (-(1/4)*|t|) := by
  cases k
  · exact capillary_zeroth_kernel_decay t
  · exact smoothed_decay_of_actual_envelope capillaryModel (by norm_num [capillaryModel]) (k:=.first) (a:=1/4)
      (by decide) (by norm_num) (by norm_num)
      (fun z hz => (capillary_localizationSymbols_analytic hz).2.1)
      (fun z hz => capillary_first_uniform hz) (fun z hz h => capillary_first_tail hz h) t
  · exact smoothed_decay_of_actual_envelope capillaryModel (by norm_num [capillaryModel]) (k:=.second) (a:=1/4)
      (by decide) (by norm_num) (by norm_num)
      (fun z hz => (capillary_localizationSymbols_analytic hz).2.2)
      (fun z hz => capillary_second_uniform hz) (fun z hz h => capillary_second_tail hz h) t

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
