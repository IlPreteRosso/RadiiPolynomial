import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.NumericNorms
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The bounded preconditioned map, and its exact high Fourier columns.
The full signed carrier is convenient for coefficient computations. The small
finite head defect is a statement about the real, even spatial subspace. -/

noncomputable section

open RadiiPolynomial RadiiPolynomial.lpOneAlg

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

private def headLapSymbol (j : Grid) : ℂ :=
  if j.1.natAbs ≤ 20 then lap j.1 else 0

private theorem headLapSymbol_bound (j : Grid) :
    ‖headLapSymbol j‖ ≤ (20 * Real.pi)^2 := by
  unfold headLapSymbol
  split_ifs with h
  · have hZ : |j.1| ≤ (20 : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    have hR : |(j.1 : ℝ)| ≤ 20 := by exact_mod_cast hZ
    rw [lap, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_pow, abs_mul,
      abs_of_pos Real.pi_pos, mul_comm 20]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hR Real.pi_pos.le) 2
  · rw [norm_zero]
    positivity

private def headLaplacian : Family →L[ℂ] Family :=
  diagCLM headLapSymbol ((20 * Real.pi)^2) headLapSymbol_bound

private def highSymbol (j : Grid) : ℂ := if 20 < j.1.natAbs then 1 else 0

private theorem highSymbol_bound (j : Grid) : ‖highSymbol j‖ ≤ 1 := by
  unfold highSymbol
  split_ifs <;> simp

private def highIdentity : Family →L[ℂ] Family := diagCLM highSymbol 1 highSymbol_bound

/-- The bounded composite (A\Delta), with its exact identity tail. -/
def preconditionedLinear : Family →L[ℂ] Family :=
  regeneratedInverse.comp headLaplacian + highIdentity

def preconditionedG (u : Family) : Family :=
  preconditionedLinear u + regeneratedInverse (chartBeta * (u - u^3 - chartC))

def preconditionedDG (u : Family) : Family →L[ℂ] Family :=
  preconditionedLinear +
    regeneratedInverse.comp (mulLeftCLM (chartBeta * (1 - 3 * u^2)))

set_option maxRecDepth 1024 in
theorem hasFDerivAt_preconditionedG (u : Family) :
    HasFDerivAt preconditionedG (preconditionedDG u) u := by
  have h := ((hasFDerivAt_id u).sub (hasFDerivAt_pow (𝕜 := ℂ) 3 (x := u))).sub_const chartC
  have hm := (mulLeftCLM chartBeta).hasFDerivAt.comp u h
  have hA := regeneratedInverse.hasFDerivAt.comp u hm
  convert preconditionedLinear.hasFDerivAt.add hA using 1
  · rfl
  · ext x
    simp [preconditionedDG, nsmul_eq_mul]
    rw [← map_sub]
    congr 1
    ring

theorem preconditionedLinear_high (j : Grid) (hj : 20 < j.1.natAbs) :
    preconditionedLinear (familyAtom j) = familyAtom j := by
  have hz : (single j (0 : ℂ) : Family) = 0 := by rw [single_smul, zero_smul]
  simp only [preconditionedLinear, add_apply, ContinuousLinearMap.comp_apply,
    headLaplacian, highIdentity, diagCLM_single, headLapSymbol, highSymbol,
    ite_eq_right (not_le_of_gt hj), ite_eq_left hj, one_mul, zero_mul, hz, map_zero, zero_add]

theorem preconditionedLinear_head (j : Grid) (hj : j.1.natAbs ≤ 20) :
    preconditionedLinear (familyAtom j) = lap j.1 • regeneratedInverse (familyAtom j) := by
  have hz : (single j (0 : ℂ) : Family) = 0 := by rw [single_smul, zero_smul]
  simp only [preconditionedLinear, add_apply, ContinuousLinearMap.comp_apply,
    headLaplacian, highIdentity, diagCLM_single, headLapSymbol, highSymbol,
    ite_eq_left hj, ite_eq_right (not_lt_of_ge hj), mul_one, hz, add_zero]
  rw [single_smul, map_smul]

/-- The derivative defect on every high signed input column uses only the
inverse Laplacian tail. On a two-sided cosine column this is applied to
each summand. -/
theorem derivativeDefect_high (j : Grid) (hj : 60 < j.1.natAbs) :
    (ContinuousLinearMap.id ℂ Family - preconditionedDG approximation) (familyAtom j) =
      - inverseLaplacianTail 20 ((chartBeta * (1 - 3*approximation^2)) * familyAtom j) := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, preconditionedDG, add_apply,
    ContinuousLinearMap.comp_apply, mulLeftCLM_apply,
    preconditionedLinear_high _ (show 20 < j.1.natAbs by omega), sub_add_cancel_left]
  rw [regeneratedInverse_eq_tail]
  exact fun n hn => multiplier_aboveHead j n hj hn

theorem derivativeDefect_high_norm (j : Grid) (hj : 60 < j.1.natAbs) :
    ‖(ContinuousLinearMap.id ℂ Family - preconditionedDG approximation) (familyAtom j)‖ ≤
      ‖chartBeta‖ * (1 + 3 * ‖approximation‖^2) / (Real.pi * (20+1))^2 := by
  rw [derivativeDefect_high j hj, norm_neg]
  simpa only [norm_familyAtom, mul_one, Nat.cast_ofNat] using
    inverseLaplacianTail_cubic_norm 20 chartBeta approximation (familyAtom j)

set_option maxRecDepth 1024 in
/-- Radial derivative growth of the actual cubic preconditioned map. -/
theorem derivative_variation (u v : Family) :
    ‖preconditionedDG u - preconditionedDG v‖ ≤
      3 * ‖chartBeta‖ * ‖regeneratedInverse‖ * (‖u‖ + ‖v‖) * ‖u-v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he :
      (preconditionedDG u - preconditionedDG v) x =
        regeneratedInverse ((3 : ℂ) • (chartBeta * ((v-u) * ((v+u) * x)))) := by
    simp only [preconditionedDG, sub_apply, add_apply, ContinuousLinearMap.comp_apply, mulLeftCLM_apply]
    have hc : ∀ (a b c : Family), a+b-(a+c)=b-c := by intros; abel
    rw [hc, ← map_sub]
    congr 1
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [he]
  calc
    ‖regeneratedInverse ((3 : ℂ) • (chartBeta * ((v-u) * ((v+u) * x))))‖ ≤
      ‖regeneratedInverse‖ * ‖(3 : ℂ) • (chartBeta * ((v-u) * ((v+u) * x)))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖regeneratedInverse‖ * (3 * (‖chartBeta‖ * (‖v-u‖ * ((‖v‖ + ‖u‖) * ‖x‖)))) := by
      rw [norm_smul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      gcongr
      calc
        ‖chartBeta * ((v-u) * ((v+u) * x))‖ ≤ ‖chartBeta‖ * ‖(v-u) * ((v+u) * x)‖ :=
          norm_mul_le _ _
        _ ≤ ‖chartBeta‖ * (‖v-u‖ * ‖(v+u) * x‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖chartBeta‖ * (‖v-u‖ * ((‖v‖+‖u‖) * ‖x‖)) := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
    _ = _ := by rw [norm_sub_rev v u]; ring

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
