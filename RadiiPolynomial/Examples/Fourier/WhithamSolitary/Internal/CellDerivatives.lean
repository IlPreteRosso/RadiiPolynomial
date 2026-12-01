import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LocalResidual
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CenterTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact line Fourier rules for the zero-extended lifted center. -/

noncomputable section
open MeasureTheory Set Complex
open scoped FourierTransform Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private def lineExponent (ξ : ℝ) : ℂ := ((-2*Real.pi*ξ : ℝ) : ℂ)*Complex.I

private def cellIntegral (d : ℝ) (a : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in -d..d, Complex.exp (a*x)*f x

theorem fourier_cell_integral {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 ((Ioo (-d) d).indicator f) ξ = cellIntegral d (lineExponent ξ) f := by
  rw [Real.fourier_real_eq_integral_exp_smul, cellIntegral,
    intervalIntegral.integral_of_le (by linarith : -d ≤ d),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo (-d) d
  · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
    congr 2
    unfold lineExponent
    push_cast
    ring
  · simp [indicator_of_notMem hx]

private theorem cellIntegral_derivative {d : ℝ} (a : ℂ) {f g : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (h₁ : f (-d) = 0) (h₂ : f d = 0) :
    cellIntegral d a g = -a*cellIntegral d a f := by
  have hExp : Continuous (fun x : ℝ => Complex.exp (a*x)) := by fun_prop
  have hF := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have dExp (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (a*t)) (a*Complex.exp (a*x)) x := by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a).cexp
  have hD (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (a*t)*f t)
        (a*(Complex.exp (a*x)*f x)+Complex.exp (a*x)*g x) x := by
    have hh := (dExp x).mul (hf x)
    convert hh using 1
    ring
  have hIF : IntervalIntegrable (fun x : ℝ => a*(Complex.exp (a*x)*f x)) volume (-d) d :=
    ((hExp.mul hF).const_mul a).intervalIntegrable (-d) d
  have hIG : IntervalIntegrable (fun x : ℝ => Complex.exp (a*x)*g x) volume (-d) d :=
    (hExp.mul hg).intervalIntegrable (-d) d
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hD x) (hIF.add hIG)
  rw [intervalIntegral.integral_add hIF hIG, intervalIntegral.integral_const_mul,
    h₁, h₂, mul_zero, mul_zero, sub_self] at ht
  unfold cellIntegral
  exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht)).trans (by ring)

theorem fourier_cell_second_zeroTrace {d : ℝ} (hd : 0 < d) {f g h : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h)
    (fL : f (-d) = 0) (fR : f d = 0) (gL : g (-d) = 0) (gR : g d = 0) (ξ : ℝ) :
    𝓕 ((Ioo (-d) d).indicator h) ξ =
      -(((2*Real.pi*ξ : ℝ) : ℂ)^2) * 𝓕 ((Ioo (-d) d).indicator f) ξ := by
  simp only [fourier_cell_integral hd]
  rw [cellIntegral_derivative _ hg hh gL gR,
    cellIntegral_derivative _ hf (continuous_iff_continuousAt.2 fun x => (hg x).continuousAt) fL fR]
  have he : lineExponent ξ ^ 2 = -(((2*Real.pi*ξ : ℝ) : ℂ)^2) := by
    unfold lineExponent
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  calc
    _ = lineExponent ξ ^ 2 * cellIntegral d (lineExponent ξ) f := by ring
    _ = _ := by rw [he]

private theorem cosineSlope_deriv_local {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
    HasDerivAt (cosineSlope d W) (cosineTable d (derivTwoRows d W) x) x := by
  unfold cosineSlope cosineTable
  apply HasDerivAt.fun_sum
  intro n _
  have h := ((hasDerivAt_id x).const_mul ((n.val : ℝ)*Real.pi/d)).sin.const_mul
    (-((if n.val = 0 then 1 else 2)*W n*(n.val*Real.pi/d)))
  simp only [id_eq, mul_one] at h
  convert h using 1
  unfold derivTwoRows
  ring

private theorem slope_ends {N : ℕ} {d : ℝ} (hd : d ≠ 0) (W : Fin (N+1) → ℝ) :
    cosineSlope d W (-d) = 0 ∧ cosineSlope d W d = 0 := by
  constructor <;> unfold cosineSlope <;>
    simp [mul_neg, div_mul_cancel₀ _ hd, Real.sin_nat_mul_pi, Real.sin_neg]

def centerSecond (p : WaveData) (x : ℝ) : ℝ :=
  cosineTable p.halfWidth (derivTwoRows p.halfWidth (fun n => (p.projected n : ℝ))) x

def centerFourth (p : WaveData) (x : ℝ) : ℝ :=
  cosineTable p.halfWidth (derivTwoRows p.halfWidth
    (derivTwoRows p.halfWidth (fun n => (p.projected n : ℝ)))) x

def centerSlope (p : WaveData) (x : ℝ) : ℝ :=
  cosineSlope p.halfWidth (fun n => (p.projected n : ℝ)) x

def χcomplex (p : WaveData) (f : ℝ → ℝ) : ℝ → ℂ :=
  (Ioo (-(p.halfWidth : ℝ)) p.halfWidth).indicator (fun x => (f x : ℂ))

theorem centerSlope_deriv (p : WaveData) (x : ℝ) :
    HasDerivAt (centerSlope p) (centerSecond p x) x :=
  cosineSlope_deriv_local _ _ _

theorem interiorCenter_deriv (p : WaveData) (x : ℝ) :
    HasDerivAt (interiorCenter p) (centerSlope p x) x :=
  cosine_derivative _ _ _

private theorem interiorCenter_ends (p : WaveData) (hd : 0 < p.halfWidth) (hp : p.projectionChecks) :
    interiorCenter p (-p.halfWidth : ℝ) = 0 ∧ interiorCenter p p.halfWidth = 0 := by
  have hd' : (p.halfWidth : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := (p.projected_traces hp).1
  rw [← cosine_boundary hd'] at h
  exact ⟨by simpa [interiorCenter, cosineTable, Real.cos_neg, mul_neg] using h, h⟩

private theorem χ_ctr (p : WaveData) : χcomplex p (interiorCenter p) = fun x => (p.center x : ℂ) := by
  funext x
  by_cases h : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
  · simp [χcomplex, WaveData.center, zeroExtension, interiorCenter, indicator_of_mem h]
  · simp [χcomplex, WaveData.center, zeroExtension, indicator_of_notMem h]

private theorem χ_squared_ctr (p : WaveData) :
    χcomplex p (fun x => interiorCenter p x ^ 2) = fun x => ((p.center x ^ 2 : ℝ) : ℂ) := by
  funext x
  by_cases h : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
  · simp [χcomplex, WaveData.center, zeroExtension, interiorCenter, indicator_of_mem h]
  · simp [χcomplex, WaveData.center, zeroExtension, indicator_of_notMem h]

private theorem cast_deriv {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun t => (f t : ℂ)) (a : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h

theorem center_second_fourier (p : WaveData) (hd : 0 < p.halfWidth) (hp : p.projectionChecks) (ξ : ℝ) :
    𝓕 (χcomplex p (centerSecond p)) ξ =
      -(((2*Real.pi*ξ : ℝ) : ℂ)^2) * 𝓕 (fun x => (p.center x : ℂ)) ξ := by
  rw [← χ_ctr]
  have hd' : 0 < (p.halfWidth : ℝ) := by exact_mod_cast hd
  have hf := interiorCenter_ends p hd hp
  have hg := slope_ends hd'.ne' (fun n : Fin (p.order+1) => (p.projected n : ℝ))
  apply fourier_cell_second_zeroTrace hd' (g := fun x => (centerSlope p x : ℂ))
  · intro x; exact cast_deriv (interiorCenter_deriv p x)
  · intro x; exact cast_deriv (centerSlope_deriv p x)
  · unfold centerSecond cosineTable; fun_prop
  · exact_mod_cast hf.1
  · exact_mod_cast hf.2
  · exact_mod_cast hg.1
  · exact_mod_cast hg.2

def centerSquareSecond (p : WaveData) (x : ℝ) : ℝ :=
  2*(centerSlope p x)^2 + 2*interiorCenter p x*centerSecond p x

theorem center_square_second_fourier (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) (ξ : ℝ) :
    𝓕 (χcomplex p (centerSquareSecond p)) ξ =
      -(((2*Real.pi*ξ : ℝ) : ℂ)^2) * 𝓕 (fun x => ((p.center x ^ 2 : ℝ) : ℂ)) ξ := by
  rw [← χ_squared_ctr]
  have hd' : 0 < (p.halfWidth : ℝ) := by exact_mod_cast hd
  have hf := interiorCenter_ends p hd hp
  apply fourier_cell_second_zeroTrace hd' (g := fun x => ((2*interiorCenter p x*centerSlope p x : ℝ) : ℂ))
  · intro x
    apply cast_deriv
    convert (interiorCenter_deriv p x).pow 2 using 1
    simp
  · intro x
    apply cast_deriv
    convert ((interiorCenter_deriv p x).const_mul 2).mul (centerSlope_deriv p x) using 1
    unfold centerSquareSecond
    ring
  · unfold centerSquareSecond centerSlope centerSecond interiorCenter cosineSlope cosineTable
    fun_prop
  · change ((interiorCenter p (-(p.halfWidth : ℝ)) ^ 2 : ℝ) : ℂ) = 0
    simp [hf.1]
  · change ((interiorCenter p (p.halfWidth : ℝ) ^ 2 : ℝ) : ℂ) = 0
    simp [hf.2]
  · rw [hf.1, mul_zero, zero_mul, Complex.ofReal_zero]
  · rw [hf.2, mul_zero, zero_mul, Complex.ofReal_zero]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
