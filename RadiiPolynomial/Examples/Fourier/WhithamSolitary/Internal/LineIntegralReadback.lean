import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LineConvolution
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.InverseCalculus
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ProfileReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TermKernelProperties

noncomputable section
open MeasureTheory ContinuousLinearMap Complex Set
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem lineMultiplier_ae_inverse (w : ℝ → ℂ) (hw : Measurable w)
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C)
    (u : ComplexL2) (hI : Integrable ((𝓕 u : ComplexL2) : ℝ → ℂ)) :
    (fun x => lineMultiplier w hw C hC₀ hC u x) =ᵐ[volume]
      𝓕⁻ (fun z => w z*(𝓕 u : ComplexL2) z) := by
  let A := mulOperator w hw C hC₀ hC (𝓕 u : ComplexL2)
  let f := fun z => w z*(𝓕 u : ComplexL2) z
  have he : A =ᵐ[volume] f := mulOperator_coeff w hw C hC₀ hC _
  have hf := (Lp.memLp A).ae_eq he
  have hF : Integrable f := hI.bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hLp : hf.toLp f = A := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans he.symm
  change (fun x => (𝓕⁻ A : ComplexL2) x) =ᵐ[volume] 𝓕⁻ f
  have h := inverse_fourier_ae_L2 hF hf
  rw [hLp] at h
  exact h.symm

/-- The actual angular second term includes the constant that is separated
before regularization for gravity. -/
def gravityLocal (m : GraphModel) (k : CenterTerm) : ℂ :=
  if k = .second ∧ m.surfaceTension = 0 then (m.speed : ℂ)⁻¹ else 0

def fullAngularTerm (m : GraphModel) (k : CenterTerm) (x : ℝ) : ℂ :=
  angularTerm m k x - gravityLocal m k

theorem fullAngular_zero (m : GraphModel) (hm : 0 ≤ m.surfaceTension) (x : ℝ) :
    fullAngularTerm m .zero x =
      (((whithamSymbol m.surfaceTension (frequency x) : ℂ) - m.speed) *
        (RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift x : ℂ))⁻¹ := by
  change zerothAngular m x - (0:ℂ) = _
  rw [sub_zero]
  exact zerothAngular_formula m hm x

theorem fullAngular_first (m : GraphModel) (x : ℝ) :
    fullAngularTerm m .first x = derivativeFrequency x * fullAngularTerm m .zero x := by
  change derivativeFrequency x * zerothAngular m x - (0:ℂ) =
    derivativeFrequency x * (zerothAngular m x - (0:ℂ))
  simp

theorem fullAngular_second (m : GraphModel) (hm : 0 ≤ m.surfaceTension) (x : ℝ) :
    fullAngularTerm m .second x = ((whithamSymbol m.surfaceTension (frequency x) : ℂ)-m.speed)⁻¹ := by
  unfold fullAngularTerm gravityLocal angularTerm
  change (dispersionRoot m.surfaceTension ((frequency x:ℝ):ℂ)-(m.speed:ℂ))⁻¹ +
      (if m.surfaceTension = 0 then (m.speed : ℂ)⁻¹ else 0) -
      (if CenterTerm.second = CenterTerm.second ∧ m.surfaceTension = 0 then (m.speed : ℂ)⁻¹ else 0) = _
  rw [dispersionRoot_ofReal hm]
  simp

theorem fullAngular_second_lift (m : GraphModel) (hm : 0 ≤ m.surfaceTension)
    (hν : 0 ≤ m.lift) (x : ℝ) :
    fullAngularTerm m .second x = (RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift x : ℂ)*fullAngularTerm m .zero x := by
  rw [fullAngular_zero m hm,fullAngular_second m hm,mul_inv_rev,← mul_assoc]
  have h : (RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift; positivity)
  rw [mul_inv_cancel₀ h,one_mul]

theorem term_multiplier_deriv2_identity (m : GraphModel) (hm : 0 ≤ m.surfaceTension)
    (hν : 0 ≤ m.lift) (x : ℝ) :
    fullAngularTerm m .second x =
      fullAngularTerm m .zero x - (m.lift:ℂ)*(derivativeFrequency x*(derivativeFrequency x*fullAngularTerm m .zero x)) := by
  rw [fullAngular_second_lift m hm hν]
  let q := frequency x
  let z := fullAngularTerm m .zero x
  change ((1+m.lift*q^2 : ℝ) : ℂ)*z = z - (m.lift:ℂ)*(Complex.I*(q:ℂ)*(Complex.I*(q:ℂ)*z))
  push_cast
  have he : (Complex.I*(q:ℂ))^2 = -(q:ℂ)^2 := by rw [mul_pow,Complex.I_sq,neg_one_mul]
  rw [show Complex.I*(q:ℂ)*(Complex.I*(q:ℂ)*z) = (Complex.I*(q:ℂ))^2*z by ring,he]
  ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
