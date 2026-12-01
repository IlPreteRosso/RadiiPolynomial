import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellDerivatives
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The physical product rule as an equality of Fourier integrals. -/

noncomputable section
open MeasureTheory Set Complex
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def frequency (ξ : ℝ) : ℝ := 2 * Real.pi * ξ

def derivativeFrequency (ξ : ℝ) : ℂ := Complex.I * frequency ξ

theorem inverse_hasDerivAt {f : ℝ → ℂ} (hf : Integrable f)
    (hxf : Integrable (fun x => x • f x)) (t : ℝ) :
    HasDerivAt (𝓕⁻ f) (𝓕⁻ (fun x => derivativeFrequency x * f x) t) t := by
  have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have h := (Real.hasDerivAt_fourier hf hxf (-t)).scomp t hNeg
  have hE : (𝓕⁻ f) = (𝓕 f) ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg f)
  rw [hE,Real.fourierInv_eq_fourier_neg]
  have hN : ∀ x : ℝ, (-2 * (Real.pi : ℂ) * Complex.I * x) • f x =
      -(derivativeFrequency x * f x) := by
    intro x
    unfold derivativeFrequency frequency
    push_cast
    simp only [smul_eq_mul]
    ring
  simp_rw [hN] at h
  have hFourier : 𝓕 (fun x => -(derivativeFrequency x * f x)) (-t) =
      -𝓕 (fun x => derivativeFrequency x * f x) (-t) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_neg, integral_neg]
  rwa [hFourier, neg_one_smul, neg_neg] at h

private theorem centerInterior_zeroEnds (p : WaveData) (hd : 0 < p.halfWidth) (hp : p.projectionChecks) :
    interiorCenter p (-p.halfWidth : ℝ) = 0 ∧ interiorCenter p p.halfWidth = 0 := by
  have hd' : (p.halfWidth : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := (p.projected_traces hp).1
  rw [← cosine_boundary hd'] at h
  exact ⟨by simpa [interiorCenter, cosineTable, Real.cos_neg, mul_neg] using h, h⟩

private theorem centerSlope_zeroEnds (p : WaveData) (hd : 0 < p.halfWidth) :
    centerSlope p (-p.halfWidth : ℝ) = 0 ∧ centerSlope p p.halfWidth = 0 := by
  have hd' : (p.halfWidth : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor <;> unfold centerSlope cosineSlope <;>
    simp [mul_neg, div_mul_cancel₀ _ hd', Real.sin_nat_mul_pi, Real.sin_neg]

private theorem castDeriv {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun t => (f t : ℂ)) (a : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Zero traces on the pinned center and its first derivative eliminate
the boundary terms for arbitrary twice differentiable perturbations. -/
theorem second_fourier_center_mul (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) {u u' u'' : ℝ → ℂ}
    (h₁ : ∀ x, HasDerivAt u (u' x) x) (h₂ : ∀ x, HasDerivAt u' (u'' x) x)
    (h₃ : Continuous u'') (ξ : ℝ) :
    𝓕 ((Ioo (-(p.halfWidth : ℝ)) p.halfWidth).indicator
      (fun x => (centerSecond p x : ℂ)*u x+2*(centerSlope p x : ℂ)*u' x+
        (interiorCenter p x : ℂ)*u'' x)) ξ =
      -((frequency ξ : ℂ)^2) *
        𝓕 ((Ioo (-(p.halfWidth : ℝ)) p.halfWidth).indicator
          (fun x => (interiorCenter p x : ℂ)*u x)) ξ := by
  have hC (x) := castDeriv (interiorCenter_deriv p x)
  have hD (x) := castDeriv (centerSlope_deriv p x)
  have hc := centerInterior_zeroEnds p hd hp
  have hd₁ := centerSlope_zeroEnds p hd
  have hd' : 0 < (p.halfWidth : ℝ) := Nat.cast_pos.2 hd
  unfold frequency
  apply fourier_cell_second_zeroTrace hd'
    (g := fun x => (centerSlope p x : ℂ)*u x+(interiorCenter p x : ℂ)*u' x)
  · exact fun x => (hC x).mul (h₁ x)
  · intro x
    have h := ((hD x).mul (h₁ x)).add ((hC x).mul (h₂ x))
    convert h using 1
    ring
  · have hc' : Continuous u := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
    have hd' : Continuous u' := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
    unfold centerSecond centerSlope interiorCenter cosineTable cosineSlope
    fun_prop
  · simp [hc.1]
  · simp [hc.2]
  · simp [hc.1,hd₁.1]
  · simp [hc.2,hd₁.2]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
