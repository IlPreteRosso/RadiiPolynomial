import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointCertificate

/-! The continuation verifier has just three exact algebraic delay phases. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.DelayConstants

open RadiiPolynomial.Examples.Marchal
open Complex (I)

noncomputable section

def root₁ : ℂ := -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I
def root₂ : ℂ := -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I

private theorem phase_add_modes (θ : ℝ) (k l : ℤ) :
    phase θ (k + l) = phase θ k * phase θ l := by
  simp only [phase, Int.cast_add, add_mul, Complex.exp_add]

theorem phase_angle_one : phase angle 1 = root₁ := by
  simp only [phase, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  rw [show angle = Real.pi / 3 + Real.pi by unfold angle; ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold root₁
  push_cast
  ring

theorem phase_angle_two : phase angle 2 = root₂ := by
  have h := delay_symbol 1
  rw [ite_eq_right (by norm_num : ¬ (3 : ℤ) ∣ 1), phase_angle_one] at h
  have h₂ : phase (2 * angle) 1 = phase angle 2 := by
    unfold phase
    push_cast
    congr 1
    ring
  rw [h₂] at h
  unfold root₂ root₁ at *
  linear_combination -3 * h

theorem phase_angle_mod (k : ℤ) :
    phase angle k = if k % 3 = 0 then 1 else if k % 3 = 1 then root₁ else root₂ := by
  have h : phase angle k = phase angle (k % 3) := by
    calc
      phase angle k = phase angle (3 * (k / 3) + k % 3) :=
        congrArg (phase angle) (by omega)
      _ = _ := by
        rw [phase_add_modes, (phase_angle_eq_one _).2 ⟨k / 3, rfl⟩, one_mul]
  rw [h]
  have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · simp [hm, phase]
  · simp [hm, phase_angle_one]
  · simp [hm, phase_angle_two]

end
end RadiiPolynomial.Examples.Marchal.Internal.DelayConstants
