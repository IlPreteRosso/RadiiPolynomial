import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Right-half-plane criterion for the Whitham dispersion square on the
two actually used strips. It fixes the branch of the complex square root. -/

noncomputable section
open Complex Set

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def dispersionSq (T : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.tanh z * ((1 + T*z^2)/z)

private theorem sinh_parts (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  set x := z.re
  set y := z.im
  have hz : (↑x : ℂ) + (↑y : ℂ)*Complex.I = z := Complex.re_add_im z
  rw [← hz, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, and_self]

private theorem cosh_parts (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  set x := z.re
  set y := z.im
  have hz : (↑x : ℂ) + (↑y : ℂ)*Complex.I = z := Complex.re_add_im z
  rw [← hz, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, and_self]

theorem cosh_ne_zero_of_strip {z : ℂ} (hz : |z.im| < Real.pi/2) :
    Complex.cosh z ≠ 0 := by
  have hy := abs_lt.1 hz
  have h := mul_pos (Real.cosh_pos z.re) (Real.cos_pos_of_mem_Ioo hy)
  rw [← (cosh_parts z).1] at h
  intro hzero
  rw [hzero, Complex.zero_re] at h
  exact (lt_irrefl 0) h

theorem normSq_cosh_strip_formula (z : ℂ) :
    Complex.normSq (Complex.cosh z) = Real.cosh z.re^2 - Real.sin z.im^2 := by
  rw [Complex.normSq_apply, (cosh_parts z).1, (cosh_parts z).2]
  linear_combination (Real.cosh z.re)^2 * (Real.sin_sq_add_cos_sq z.im) -
    (Real.sin z.im)^2 * (Real.cosh_sq_sub_sinh_sq z.re)

theorem normSq_sinh_strip_formula (z : ℂ) :
    Complex.normSq (Complex.sinh z) = Real.sinh z.re^2 + Real.sin z.im^2 := by
  rw [Complex.normSq_apply, (sinh_parts z).1, (sinh_parts z).2]
  linear_combination (Real.sinh z.re)^2 * (Real.sin_sq_add_cos_sq z.im) +
    (Real.sin z.im)^2 * (Real.cosh_sq_sub_sinh_sq z.re)

private theorem tanh_parts (z : ℂ) (hz : Complex.cosh z ≠ 0) :
    let D := 2 * Complex.normSq (Complex.cosh z)
    (Complex.tanh z).re = Real.sinh (2*z.re) / D ∧
    (Complex.tanh z).im = Real.sin (2*z.im) / D := by
  have hn := (Complex.normSq_pos.2 hz).ne'
  simp only [Complex.tanh_eq_sinh_div_cosh]
  constructor
  · rw [Complex.div_re, (sinh_parts z).1, (sinh_parts z).2, (cosh_parts z).1, (cosh_parts z).2,
      Real.sinh_two_mul]
    field_simp
    have h := Real.sin_sq_add_cos_sq z.im
    linear_combination Real.sinh z.re * h
  · rw [Complex.div_im, (sinh_parts z).1, (sinh_parts z).2, (cosh_parts z).1, (cosh_parts z).2,
      Real.sin_two_mul]
    field_simp
    have h := Real.cosh_sq_sub_sinh_sq z.re
    linear_combination (Real.sin z.im * Real.cos z.im) * h

private theorem dispersion_linear_parts (T : ℝ) (z : ℂ) (hz : z ≠ 0) :
    let r := z.re^2+z.im^2
    (((1+(T : ℂ)*z^2)/z).re = z.re*(1+T*r)/r) ∧
    (((1+(T : ℂ)*z^2)/z).im = -z.im*(1-T*r)/r) := by
  have hn := (Complex.normSq_pos.2 hz).ne'
  have hNorm : Complex.normSq z = z.re^2+z.im^2 := by simp [Complex.normSq_apply, pow_two]
  rw [hNorm] at hn
  constructor
  · simp only [Complex.div_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      pow_two, zero_mul, sub_zero, zero_add, hNorm]
    field_simp
    ring
  · simp only [Complex.div_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      pow_two, zero_mul, sub_zero, zero_add, hNorm]
    field_simp
    ring

private theorem real_hyperbolic_lower (x : ℝ) : 2*x^2 ≤ x * Real.sinh (2*x) := by
  by_cases hx : 0 ≤ x
  · have h := (Real.self_le_sinh_iff).2 (show 0 ≤ 2*x by positivity)
    calc
      _ = x * (2*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hx
  · have h := (Real.sinh_le_self_iff).2 (show 2*x ≤ 0 by linarith)
    calc
      _ = x*(2*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left h (le_of_not_ge hx)

private theorem real_trig_bounds {y : ℝ} (hy : |y| < Real.pi/2) :
    (0 ≤ y * Real.sin (2*y)) ∧ (y * Real.sin (2*y) ≤ 2*y^2) ∧
    (y ≠ 0 → 0 < y * Real.sin (2*y)) := by
  have hY := abs_lt.1 hy
  have hhi : y * Real.sin (2*y) ≤ 2*y^2 := by
    by_cases h : 0 ≤ y
    · have hh := Real.sin_le (show 0 ≤ 2*y by positivity)
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hh h
    · have hh := Real.le_sin (show 2*y ≤ 0 by linarith)
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonpos_left hh (le_of_not_ge h)
  have hp : y ≠ 0 → 0 < y * Real.sin (2*y) := by
    intro hy0
    rcases lt_or_gt_of_ne hy0 with h|h
    · exact mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hY.1]) (by linarith))
    · exact mul_pos h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hY.2]))
  refine ⟨?_, hhi, hp⟩
  by_cases h : y = 0
  · simp [h]
  · exact (hp h).le

/-- A sufficient interval-width criterion for the principal dispersion root.
It covers the actual gravity strip and the actual (T=3) strip. -/
theorem dispersionSq_re_pos {T a : ℝ} (hT : 0 ≤ T) (ha : a < Real.pi/2)
    (hTa : 2*T*a^2 < 1) {z : ℂ} (hz : |z.im| ≤ a) : 0 < (dispersionSq T z).re := by
  by_cases h0 : z = 0
  · simp [dispersionSq, h0]
  have hy := hz.trans_lt ha
  have hcosh := cosh_ne_zero_of_strip hy
  let x := z.re
  let y := z.im
  let r := x^2+y^2
  let A := x * Real.sinh (2*x)
  let B := y * Real.sin (2*y)
  have hA : 2*x^2 ≤ A := real_hyperbolic_lower x
  have hb := real_trig_bounds hy
  have hB : 0 ≤ B := hb.1
  have hBy : B ≤ 2*y^2 := hb.2.1
  have hTr : 0 ≤ T*r := by dsimp [r]; positivity
  have hY : 2*T*y^2 < 1 := by
    have hy2 : y^2 ≤ a^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg y) hz 2
      rwa [sq_abs] at h
    exact (mul_le_mul_of_nonneg_left hy2 (by positivity)).trans_lt hTa
  have hN : 0 < (1+T*r)*A + (1-T*r)*B := by
    by_cases h : T*r ≤ 1
    · by_cases hx : x = 0
      · have hy0 : y ≠ 0 := fun he => h0 (Complex.ext hx he)
        have hBr : 0 < B := hb.2.2 hy0
        have hTr' : T*r < 1 := by
          dsimp [r]; rw [hx, zero_pow (by decide), zero_add]
          linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity))
          (mul_pos (sub_pos.2 hTr') hBr)
      · have hxP : 0 < A := (mul_pos (by norm_num) (sq_pos_of_ne_zero hx)).trans_le hA
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hxP)
          (mul_nonneg (sub_nonneg.2 h) hB)
    · have hxY : y^2 < x^2 := by
        by_contra hxy
        have hh := mul_le_mul_of_nonneg_left (show x^2+y^2 ≤ 2*y^2 by linarith) hT
        have h' : T*r < 1 := by dsimp [r]; linarith
        exact h h'.le
      have hBA : B < A := (hBy.trans_lt (by linarith)).trans_le hA
      have hplus : 0 < A+B := add_pos_of_pos_of_nonneg (hB.trans_lt hBA) hB
      have hh : 0 ≤ T*r*(A-B) := mul_nonneg hTr (sub_nonneg.2 hBA.le)
      linarith only [hplus, hh, show (1+T*r)*A+(1-T*r)*B = (A+B)+T*r*(A-B) by ring]
  have hden : 0 < 2*Complex.normSq (Complex.cosh z) :=
    mul_pos (by norm_num) (Complex.normSq_pos.2 hcosh)
  have hr : 0 < r := by
    have h := Complex.normSq_pos.2 h0
    simpa [Complex.normSq_apply, r, x, y, pow_two] using h
  unfold dispersionSq
  rw [ite_eq_right h0, Complex.mul_re, (tanh_parts z hcosh).1, (tanh_parts z hcosh).2,
    (dispersion_linear_parts T z h0).1, (dispersion_linear_parts T z h0).2]
  change 0 < Real.sinh (2*x) / (2*Complex.normSq _) * (x*(1+T*r)/r) -
    Real.sin (2*y) / (2*Complex.normSq _) * (-y*(1-T*r)/r)
  have he :
      Real.sinh (2*x) / (2*Complex.normSq (Complex.cosh z)) * (x*(1+T*r)/r) -
        Real.sin (2*y) / (2*Complex.normSq (Complex.cosh z)) * (-y*(1-T*r)/r) =
      ((1+T*r)*A + (1-T*r)*B) / ((2*Complex.normSq (Complex.cosh z))*r) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
    congr 1
    dsimp only [A, B]
    ring
  rw [he]
  exact div_pos hN (mul_pos hden hr)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
