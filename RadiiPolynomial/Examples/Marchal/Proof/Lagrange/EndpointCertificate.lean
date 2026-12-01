import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointData
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Cyclic delay and side lengths at the Lagrange endpoint

The cyclic delay gives a Fourier projection multiplier. The side-length identity
determines the inverse-distance factors in the exact endpoint equations. -/

namespace RadiiPolynomial.Examples.Marchal

open RadiiPolynomial.Fourier
open RadiiPolynomial.WeightedLp.Bilateral RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section
private theorem phase_add (θ ψ : ℝ) (k : ℤ) :
    phase (θ + ψ) k = phase θ k * phase ψ k := by
  unfold phase
  push_cast
  rw [show (k : ℂ) * ((θ : ℂ) + (ψ : ℂ)) * I =
    (k : ℂ) * (θ : ℂ) * I + (k : ℂ) * (ψ : ℂ) * I by ring, Complex.exp_add]

private theorem phase_cube (k : ℤ) : phase angle k ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one, ← phase_add, ← phase_add]
  unfold phase angle
  push_cast
  rw [show (k : ℂ) * (4 * (Real.pi : ℂ) / 3 + 4 * (Real.pi : ℂ) / 3 +
    4 * (Real.pi : ℂ) / 3) * I = (↑(2 * k : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_angle_eq_one (k : ℤ) : phase angle k = 1 ↔ 3 ∣ k := by
  unfold phase angle
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hm := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at hm
    have h : ((2 * k : ℤ) : ℝ) * Real.pi = ((3 * j : ℤ) : ℝ) * Real.pi := by
      push_cast
      nlinarith
    have hh : 2 * k = 3 * j := by
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero h)
    omega
  · rintro ⟨j, rfl⟩
    refine ⟨2 * j, ?_⟩
    push_cast
    ring

/-- The two delay differences, scaled by C⁻³ = 1/3 at the Lagrange triangle,
are the complementary projection of the cyclic time-shift average. -/
theorem delay_symbol (k : ℤ) :
    (2 - phase angle k - phase (2 * angle) k) / 3 = if 3 ∣ k then 0 else 1 := by
  rw [two_mul, phase_add]
  by_cases h : 3 ∣ k
  · rw [ite_eq_left h, (phase_angle_eq_one k).mpr h]
    norm_num
  · rw [ite_eq_right h]
    have hr := phase_cube k
    have hn : phase angle k - 1 ≠ 0 := sub_ne_zero.mpr (mt (phase_angle_eq_one k).mp h)
    have hf : (phase angle k - 1) *
        (phase angle k * phase angle k + phase angle k + 1) = 0 := by
      linear_combination hr
    have hs := (mul_eq_zero.mp hf).resolve_left hn
    linear_combination -hs / 3

private theorem phase_double (θ : ℝ) (k : ℤ) : phase (2 * θ) k = phase θ (2 * k) := by
  unfold phase
  push_cast
  congr 1
  ring

private theorem norm_sq_one_sub_phase_angle (k : ℤ) (hk : ¬ 3 ∣ k) :
    ‖1 - phase angle k‖ ^ 2 = 3 := by
  have hd := delay_symbol k
  rw [ite_eq_right hk, two_mul, phase_add] at hd
  have he : (1 - phase angle k) ^ 2 = -3 * phase angle k := by
    linear_combination -3 * hd
  have h := congrArg norm he
  simpa [norm_pow, norm_mul, phase_norm] using h

/-- Both side lengths have cube 3, derived from the actual triangle radius and delays. -/
theorem triangle_side_cube (k : ℤ) (hk : ¬ 3 ∣ k) (t : ℝ) (j : ℤ)
    (hj : j = 1 ∨ j = 2) :
    ‖triangleLoop k t - triangleLoop k (t + (j : ℝ) * angle)‖ ^ 3 = 3 := by
  let r := triangleRadius
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr6 : r ^ 6 = 1 / 3 := by
    dsimp only [r, triangleRadius]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [Real.rpow_neg_one, one_div]
  have hPhase : ‖1 - phase ((j : ℝ) * angle) k‖ ^ 2 = 3 := by
    rcases hj with rfl | rfl
    · simpa using norm_sq_one_sub_phase_angle k hk
    · rw [Int.cast_ofNat, phase_double]
      exact norm_sq_one_sub_phase_angle (2 * k) (by omega)
  have hFac : triangleLoop k t - triangleLoop k (t + (j : ℝ) * angle) =
      (r : ℂ) * phase t k * (1 - phase ((j : ℝ) * angle) k) := by
    unfold triangleLoop
    rw [phase_add]
    ring
  rw [hFac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    phase_norm, mul_one]
  let s : ℝ := ‖1 - phase ((j : ℝ) * angle) k‖
  have hs : s ^ 2 = 3 := hPhase
  have hSquare : ((r * s) ^ 3) ^ 2 = 3 ^ 2 := by
    calc
      _ = r ^ 6 * (s ^ 2) ^ 3 := by ring
      _ = _ := by rw [hr6, hs]; norm_num
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hSquare).resolve_right ?_
  have hNonneg : 0 ≤ (r * s)^3 := pow_nonneg (mul_nonneg hr.le (norm_nonneg _)) _
  linarith

end

end RadiiPolynomial.Examples.Marchal
