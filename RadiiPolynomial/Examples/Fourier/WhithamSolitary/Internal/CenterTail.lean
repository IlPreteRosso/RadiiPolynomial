import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphCenter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
For the actual cosine centers, the first four traces let the derivatives pass
through the zero extension in the Fourier formula. The two integrations by
parts are applied twice.
-/

noncomputable section
open MeasureTheory Set
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

def cellExtension (d : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (-d) d).indicator f

private def expCellIntegral (d : ℝ) (c : ℂ) (f : ℝ → ℝ) : ℂ :=
  ∫ x in -d..d, Complex.exp (c*x)*(f x : ℂ)

private theorem fourier_cellExtension {d : ℝ} (hd : 0 ≤ d) (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (cellExtension d f t : ℂ)) ξ =
      expCellIntegral d ((↑(-2*Real.pi*ξ : ℝ) : ℂ)*Complex.I) f := by
  rw [Real.fourier_real_eq_integral_exp_smul, expCellIntegral,
    intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
  have heq : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      (cellExtension d f v : ℂ)) =
      (Ioo (-d) d).indicator
        (fun x : ℝ => Complex.exp (((↑(-2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)*x)*(f x : ℂ)) := by
    funext x
    unfold cellExtension
    by_cases hx : x ∈ Ioo (-d) d
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
      congr 2
      push_cast
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  rw [heq, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo]

private theorem expCellIntegral_derivative {d : ℝ} (_hd : 0 ≤ d)
    (c : ℂ) {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hl : f (-d) = 0) (hr : f d = 0) :
    expCellIntegral d c g = -c*expCellIntegral d c f := by
  have hfcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hExp : Continuous (fun t : ℝ => Complex.exp (c*t)) := by fun_prop
  have hF : Continuous (fun t : ℝ => (f t : ℂ)) := Complex.continuous_ofReal.comp hfcont
  have hG : Continuous (fun t : ℝ => (g t : ℂ)) := Complex.continuous_ofReal.comp hg
  have dExp (t : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (c*t)) (c*Complex.exp (c*t)) t := by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp
  have hD (t : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (c*t)*(f t : ℂ))
        (c*(Complex.exp (c*t)*(f t : ℂ))+Complex.exp (c*t)*(g t : ℂ)) t := by
    have hcast : HasDerivAt (fun s : ℝ => (f s : ℂ)) (g t : ℂ) t :=
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t)
    have hh := (dExp t).mul hcast
    convert hh using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -d) (b := d)
    (fun t _ => hD t) ((((hExp.mul hF).const_mul c).add (hExp.mul hG)).intervalIntegrable (-d) d)
  have hIf : IntervalIntegrable (fun t : ℝ => c*(Complex.exp (c*t)*(f t : ℂ))) volume (-d) d :=
    ((hExp.mul hF).const_mul c).intervalIntegrable (-d) d
  have hIg : IntervalIntegrable (fun t : ℝ => Complex.exp (c*t)*(g t : ℂ)) volume (-d) d :=
    (hExp.mul hG).intervalIntegrable (-d) d
  rw [intervalIntegral.integral_add hIf hIg, intervalIntegral.integral_const_mul,
    hl, hr, Complex.ofReal_zero, mul_zero, mul_zero, sub_self] at hFTC
  unfold expCellIntegral
  calc
    _ = -(c*(∫ t in -d..d, Complex.exp (c*t)*(f t : ℂ))) :=
      eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hFTC)
    _ = _ := by ring

private theorem expCellIntegral_second {d : ℝ} (hd : 0 ≤ d)
    (c : ℂ) {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h)
    (hfl : f (-d) = 0) (hfr : f d = 0) (hgl : g (-d) = 0) (hgr : g d = 0) :
    expCellIntegral d c h = c^2 * expCellIntegral d c f := by
  rw [expCellIntegral_derivative hd c hg hh hgl hgr,
    expCellIntegral_derivative hd c hf (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt) hfl hfr]
  ring

def derivTwoRows {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) (n : Fin (N+1)) : ℝ :=
  -(((n.val : ℝ)*Real.pi/d)^2)*W n

private theorem cosineSlope_derivative {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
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

private theorem cosineSlope_endpoints {N : ℕ} {d : ℝ} (hd : d ≠ 0) (W : Fin (N+1) → ℝ) :
    cosineSlope d W (-d) = 0 ∧ cosineSlope d W d = 0 := by
  constructor <;> unfold cosineSlope <;>
    simp [mul_neg, div_mul_cancel₀ _ hd, Real.sin_nat_mul_pi, Real.sin_neg]

private theorem cosineTable_even' {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
    cosineTable d W (-x) = cosineTable d W x := by
  simp [cosineTable, mul_neg, Real.cos_neg]

/-- The trace conditions give an exact fourth-derivative Fourier identity
for the zero-extended center. -/
theorem WaveData.center_fourier_fourth (w : WaveData) (hd : 0 < w.halfWidth)
    (hw : w.projectionChecks) (ξ : ℝ) :
    let d : ℝ := w.halfWidth
    let W : Fin (w.order+1) → ℝ := fun n => (w.projected n : ℝ)
    let c : ℂ := (↑(-2*Real.pi*ξ : ℝ) : ℂ)*Complex.I
    𝓕 (fun t : ℝ => (cellExtension d (cosineTable d (derivTwoRows d (derivTwoRows d W))) t : ℂ)) ξ =
      c^4 * 𝓕 (fun t : ℝ => (w.center t : ℂ)) ξ := by
  dsimp only
  let d : ℝ := w.halfWidth
  let W : Fin (w.order+1) → ℝ := fun n => (w.projected n : ℝ)
  let c : ℂ := (↑(-2*Real.pi*ξ : ℝ) : ℂ)*Complex.I
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have htraces := w.projected_traces hw
  have hv : cosineTable d W d = 0 := by
    rw [cosine_boundary hd'.ne']
    exact htraces.1
  have h₂v : cosineTable d (derivTwoRows d W) d = 0 := by
    have h := cosine_second_trace hd'.ne' W
    rw [show deriv (cosineTable d W) = cosineSlope d W from
      funext (fun x => (cosine_derivative d W x).deriv)] at h
    rw [← (cosineSlope_derivative d W d).deriv, h.deriv, htraces.2, mul_zero]
  have hg := cosineSlope_endpoints hd'.ne' W
  have hg₂ := cosineSlope_endpoints hd'.ne' (derivTwoRows d W)
  change 𝓕 (fun t : ℝ => (cellExtension d (cosineTable d (derivTwoRows d (derivTwoRows d W))) t : ℂ)) ξ =
    c^4 * 𝓕 (fun t : ℝ => (cellExtension d (cosineTable d W) t : ℂ)) ξ
  simp only [fourier_cellExtension hd'.le]
  have hstep : ∀ A : Fin (w.order+1) → ℝ, cosineTable d A d = 0 →
      expCellIntegral d c (cosineTable d (derivTwoRows d A)) =
        c^2 * expCellIntegral d c (cosineTable d A) := by
    intro A hA
    have hAd := cosineSlope_endpoints hd'.ne' A
    apply expCellIntegral_second hd'.le c (cosine_derivative d A) (cosineSlope_derivative d A)
    · unfold cosineTable
      fun_prop
    · simpa only [cosineTable_even'] using hA
    · exact hA
    · exact hAd.1
    · exact hAd.2
  rw [hstep _ h₂v, hstep _ hv]
  ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
