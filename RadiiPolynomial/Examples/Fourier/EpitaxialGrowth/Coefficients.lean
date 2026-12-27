import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import RadiiPolynomial.Examples.Fourier.EpitaxialGrowth.Statement

/-!
# Fourier coefficients on the square

The functions `wave k` are orthogonal on `[0, 2 pi]²`, and an absolutely convergent series
`∑ c_j exp (i j.x)` has the numbers `c_k` as its Fourier coefficients (`fourierCoef_tsum`).
-/

noncomputable section

open MeasureTheory Set

namespace RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

theorem wave_eq (k : ℤ × ℤ) (x : ℝ × ℝ) :
    wave k x = Complex.exp (Complex.I * k.1 * x.1) * Complex.exp (Complex.I * k.2 * x.2) := by
  rw [wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_zero (x : ℝ × ℝ) : wave 0 x = 1 := by simp [wave]

theorem wave_add (j k : ℤ × ℤ) (x : ℝ × ℝ) : wave (j + k) x = wave j x * wave k x := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

theorem norm_wave (k : ℤ × ℤ) (x : ℝ × ℝ) : ‖wave k x‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_wave (k : ℤ × ℤ) : Continuous (wave k) := by unfold wave; fun_prop

theorem integral_mode (n : ℤ) :
    ∫ x in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * n * x) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  by_cases hn : n = 0
  · simp [hn]
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hn)
    rw [integral_exp_mul_complex hc, ite_eq_right hn]
    have : Complex.exp (Complex.I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [this]
    simp

theorem integral_wave (k : ℤ × ℤ) :
    ∫ x in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi), wave k x =
      if k = 0 then (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0 := by
  simp only [wave_eq]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x : ℝ => Complex.exp (Complex.I * k.1 * x))
    (fun x : ℝ => Complex.exp (Complex.I * k.2 * x)), integral_mode, integral_mode]
  by_cases h1 : k.1 = 0 <;> by_cases h2 : k.2 = 0 <;> simp [Prod.ext_iff, h1, h2, sq]

/-- An absolutely convergent series has its coefficients as Fourier coefficients. -/
theorem fourierCoef_tsum {c : ℤ × ℤ → ℂ} (hc : Summable fun k => ‖c k‖) (k : ℤ × ℤ) :
    fourierCoef (fun x => ∑' j, c j * wave j x) k = c k := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hvol : volume S ≠ ⊤ := hS.measure_lt_top.ne
  have hint (j : ℤ × ℤ) : IntegrableOn (fun x => c j * wave (j - k) x) S volume :=
    (continuous_const.mul (continuous_wave _)).continuousOn.integrableOn_compact hS
  have hnorm (j : ℤ × ℤ) (x : ℝ × ℝ) : ‖c j * wave (j - k) x‖ = ‖c j‖ := by
    rw [norm_mul, norm_wave, mul_one]
  have hs : Summable fun j => ∫ x in S, ‖c j * wave (j - k) x‖ := by
    simp only [hnorm, setIntegral_const, smul_eq_mul]
    exact hc.mul_left _
  have h := integral_tsum_of_summable_integral_norm hint hs
  have e (x : ℝ × ℝ) : (∑' j, c j * wave j x) * wave (-k) x = ∑' j, c j * wave (j - k) x := by
    rw [← tsum_mul_right]
    exact tsum_congr fun j => by rw [sub_eq_add_neg, wave_add, mul_assoc]
  rw [fourierCoef]
  simp only [e]
  rw [← h, tsum_eq_single k fun j hj => by
    rw [integral_const_mul, integral_wave, ite_eq_right (sub_ne_zero.2 hj), mul_zero],
    integral_const_mul, integral_wave, ite_eq_left (sub_self k)]
  have : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [mul_comm (c k), inv_mul_cancel_left₀ this]

end RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

end
