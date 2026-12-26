import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CosineHead
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MatrixData

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped Interval RealInnerProductSpace ENNReal FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def periodCoeff {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (show -d < d by linarith) f k

theorem periodCoeff_eq_integral {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) (k : ℤ) :
    periodCoeff hd f k = ((2*d : ℝ)⁻¹ : ℂ) *
      ∫ x in Ioo (-d) d, Complex.exp (-Complex.I * ((cellFrequency d k*x : ℝ) : ℂ)) * f x := by
  rw [periodCoeff, AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by linarith),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have he : (d - -d : ℝ) = 2*d := by ring
  simp only [smul_eq_mul, Complex.real_smul, he, one_div, Complex.ofReal_inv]
  refine congrArg (HMul.hMul _) ?_
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  rw [AddCircle.fourier_coe_apply]
  congr 1
  simp only [cellFrequency, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_intCast]
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  field_simp
  push_cast
  ring

/-- Sampling the real-line transform of the zero extension at integer cell
frequencies recovers the period coefficient, with the factor (2d). -/
theorem sample_fourier_cell {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) (k : ℤ) :
    𝓕 ((Ioo (-d) d).indicator f) ((k : ℝ)/(2*d)) =
      (2*d : ℂ) * periodCoeff hd f k := by
  rw [periodCoeff_eq_integral hd, Real.fourier_eq']
  have hc : (2*d : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd.ne')
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioo (-d) d
  · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
    congr 1
    congr 1
    simp only [cellFrequency, Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    field_simp
  · simp [indicator_of_notMem hx]

theorem periodCoeff_abs_square_sum {d : ℝ} (hd : 0 < d) {f : ℝ → ℂ}
    (h : MemLp f 2 ((volume : Measure ℝ).restrict (Ioo (-d) d))) :
    (∑' k : ℤ, ‖periodCoeff hd f k‖ ^ 2) =
      (2*d)⁻¹ * ∫ x in Ioo (-d) d, ‖f x‖ ^ (2 : ℕ) := by
  have hle : -d ≤ d := by linarith
  have h' : MemLp f 2 ((volume : Measure ℝ).restrict (Ioc (-d) d)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact h
  have hsum := AddCircle.tsum_sq_fourierCoeffOn (f := f) (show -d < d by linarith) h'
  rw [intervalIntegral.integral_of_le hle, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hsum
  have he : (d - -d : ℝ) = 2*d := by ring
  simpa only [periodCoeff, he, smul_eq_mul] using hsum

theorem analyse_integral {d : ℝ} (hd : 0 < d) {n : ℕ} (u : GraphState) (i : Fin n) :
    analyse hd n u i =
      cellScale d i.val * ∫ x in Ioo (-d) d, cellCos d i.val x * u.1 x := by
  rw [analyse_apply hd]
  change ⟪(modeL2 d i.val).1, u.1⟫ = _
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [modeL2_ae d i.val] with x hx
  rw [Real.inner_apply, hx]
  by_cases hmem : x ∈ Ioo (-d) d
  · rw [mode, indicator_of_mem hmem, indicator_of_mem hmem, mul_assoc]
  · simp [mode, indicator_of_notMem hmem]

theorem analyse_modeScale {d : ℝ} (hd : 0 < d) (i : ℕ) :
    cellScale d i * (2*d) = Real.sqrt (2*d) * modeMass i := by
  by_cases hi : i = 0
  · simp only [cellScale, modeMass, hi, ↓reduceIte, Real.sqrt_one, mul_one]
    calc
      _ = (Real.sqrt (2*d))⁻¹ * (Real.sqrt (2*d))^2 := by rw [Real.sq_sqrt (by positivity)]
      _ = _ := by field_simp
  · rw [cellScale, modeMass, ite_eq_right hi, ite_eq_right hi, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have hd' := (Real.sqrt_pos.2 hd).ne'
    calc
      _ = 2 * Real.sqrt d := by
        field_simp
        nlinarith [Real.sq_sqrt hd.le]
      _ = _ := by
        rw [show Real.sqrt 2 * Real.sqrt d * Real.sqrt 2 = Real.sqrt 2 ^ 2 * Real.sqrt d by ring,
          Real.sq_sqrt (by norm_num)]

/-- Cell analysis uses the exact bilateral Parseval weights. -/
theorem analyse_periodCoeff {d : ℝ} (hd : 0 < d) {n : ℕ} (u : GraphState) (i : Fin n) :
    analyse hd n u i =
      Real.sqrt (2*d) * modeMass i.val * (periodCoeff hd (fun x => (u.1 x : ℂ)) i.val).re := by
  rw [analyse_integral hd, ← analyse_modeScale hd, periodCoeff_eq_integral]
  have hs : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-d) d)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  let μ := (volume : Measure ℝ).restrict (Ioo (-d) d)
  let K := fun x : ℝ => Complex.exp (-Complex.I * (cellFrequency d i.val * x : ℝ))
  have hI : Integrable (fun x => K x * (u.1 x : ℂ)) μ := by
    have hu : Integrable (fun x => (u.1 x : ℂ)) μ :=
      ((Lp.memLp u.1).restrict (Ioo (-d) d)).ofReal.integrable (by norm_num)
    apply hu.norm.mono' ((show Continuous K by unfold K; fun_prop).aestronglyMeasurable.mul
      hu.aestronglyMeasurable)
    filter_upwards with x
    have hK : ‖K x‖ = 1 := by simp [K, Complex.norm_exp, Complex.mul_re]
    change ‖K x * (u.1 x : ℂ)‖ ≤ ‖(u.1 x : ℂ)‖
    rw [norm_mul, hK, one_mul]
  rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hR : (∫ x, K x * (u.1 x : ℂ) ∂μ).re =
      ∫ x, cellCos d i.val x * u.1 x ∂μ := by
    change Complex.reCLM (∫ x, K x * (u.1 x : ℂ) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hI]
    apply integral_congr_ae
    filter_upwards with x
    change (K x * (u.1 x : ℂ)).re = _
    simp [K, cellCos, Complex.mul_re, Complex.exp_re, Complex.mul_im]
  change _ = cellScale d i.val * (2*d) *
    ((2*d)⁻¹ * (∫ x, K x * (u.1 x : ℂ) ∂μ).re)
  rw [hR]
  field_simp
  rfl

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
