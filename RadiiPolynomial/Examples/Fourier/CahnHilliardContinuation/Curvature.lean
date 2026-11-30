import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.RegeneratedMap
import Mathlib.Analysis.Real.Pi.Bounds

/-! A conservative Lean-checked curvature and high-column budget for the
actual regenerated continuation data. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem half_sum_norm (a b : Grid) :
    ‖(1/2 : ℂ) • (familyAtom a + familyAtom b)‖ ≤ 1 := by
  have h : ‖familyAtom a + familyAtom b‖ ≤ 2 := by
    simpa only [norm_familyAtom, one_add_one_eq_two] using norm_add_le (familyAtom a) (familyAtom b)
  rw [norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
  linarith

theorem beta_norm_bound : ‖chartBeta‖ ≤ 44 := by
  have h₁ : ‖gen₁‖ ≤ 1 := half_sum_norm (0,1,0) (0,-1,0)
  have h₂ : ‖gen₂‖ ≤ 1 := half_sum_norm (0,0,1) (0,0,-1)
  have h1' : ‖1 + gen₁‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  have h2' : ‖1 - gen₂^2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have hsq : ‖gen₂^2‖ ≤ 1 := (norm_pow_le _ _).trans (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    linarith
  have h41 : ‖(41 : Family)‖ = 41 := by
    rw [show (41 : Family) = (41 : ℂ) • (1 : Family) by simp only [Algebra.smul_def, map_ofNat, mul_one],
      norm_smul, norm_one, mul_one]
    norm_num
  unfold chartBeta
  refine (norm_sub_le _ _).trans ?_
  rw [h41, norm_smul, show ‖(3/4 : ℂ)‖ = 3/4 by norm_num [norm_div]]
  have hp : ‖(1 + gen₁) * (1 - gen₂^2)‖ ≤ 2*2 :=
    (norm_mul_le _ _).trans (mul_le_mul h1' h2' (norm_nonneg _) (by norm_num))
  linarith

set_option maxRecDepth 1024 in
theorem regenerated_curvature (u : Family) (hu : ‖u-approximation‖ ≤ 0.0000411693) :
    ‖preconditionedDG u - preconditionedDG approximation‖ ≤ 2400 * ‖u-approximation‖ := by
  have hnorm : ‖u‖ ≤ 381/1000 + 0.0000411693 := by
    have h := norm_add_le (u-approximation) approximation
    rw [sub_add_cancel] at h
    linarith [approximation_norm_bound]
  refine (derivative_variation u approximation).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    3 * ‖chartBeta‖ * ‖regeneratedInverse‖ * (‖u‖ + ‖approximation‖) ≤
      3 * 44 * (4659/200) * ((381/1000 + 0.0000411693) + 381/1000) := by
        have hpre : 3 * ‖chartBeta‖ * ‖regeneratedInverse‖ ≤ 3*44*(4659/200) :=
          mul_le_mul (mul_le_mul_of_nonneg_left beta_norm_bound (by norm_num))
            regeneratedInverse_norm (norm_nonneg _) (by norm_num)
        exact mul_le_mul hpre (add_le_add hnorm approximation_norm_bound) (by positivity) (by norm_num)
    _ ≤ 2400 := by norm_num

set_option maxRecDepth 1024 in
theorem regenerated_tail_budget (j : Grid) (hj : 60 < j.1.natAbs) :
    ‖(ContinuousLinearMap.id ℂ Family - preconditionedDG approximation) (familyAtom j)‖ ≤ 0.016 := by
  have hπ : 3 ≤ Real.pi := Real.pi_gt_three.le
  have hdenom : (3 * (20+1 : ℝ))^2 ≤ (Real.pi * (20+1 : ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hπ (by positivity)) 2
  refine (derivativeDefect_high_norm j hj).trans ?_
  calc
    ‖chartBeta‖ * (1+3*‖approximation‖^2) / (Real.pi * (20+1))^2 ≤
      44 * (1+3*(381/1000)^2) / (3 * (20+1))^2 := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) approximation_norm_bound 2
        have ha : 1+3*‖approximation‖^2 ≤ 1+3*((381/1000 : ℝ)^2) := by linarith
        have hpos : 0 ≤ (Real.pi * (20+1 : ℝ))^2 := sq_nonneg _
        have hnum : 0 ≤ 44 * (1+3*(381/1000 : ℝ)^2) := by norm_num
        have hsmall : 0 < (3 * (20+1 : ℝ))^2 := by norm_num
        exact (div_le_div_of_nonneg_right
          (mul_le_mul beta_norm_bound ha (by positivity) (by norm_num)) hpos).trans
            (div_le_div_of_nonneg_left hnum hsmall hdenom)
    _ ≤ 0.016 := by norm_num

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
