import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedY
import Mathlib.Analysis.Real.Pi.Bounds
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.NumericNorms

/-! Exact quantitative distance from the dyadic snapped certificate inputs
to the decoded binary64 center and inverse. -/
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

private def centerDiff (n : Grid) : ℚ :=
  centerCoefficient n.1.natAbs n.2.1.natAbs n.2.2.natAbs -
    (centerInt n.1 n.2.1 n.2.2 : ℚ) / scale

private def inverseDiff (j : ℕ) (n : Grid) : ℚ :=
  (inverseCoefficient n.1.natAbs j n.2.1.natAbs n.2.2.natAbs -
    (inverseInt n.1.natAbs j n.2.1 n.2.2 : ℚ) / scale) / (if j=0 then 1 else 2)

theorem centerSnapMass : (∑ n ∈ modeBox, |centerDiff n|) ≤ (6/10^14 : ℚ) := by native_decide

theorem inverseSnapMass : ∀ j : Fin 21, (∑ n ∈ modeBox, |inverseDiff j n|) ≤
    (7/10^14 : ℚ) := by native_decide

theorem realPiSquare_error : |Real.pi^2 - (piSquareNum : ℝ) / scale| ≤ 1/10^12 := by
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159265358979323846)
    Real.pi_gt_d20.le 2
  have hu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  apply abs_le.mpr
  norm_num [piSquareNum, scale] at hl hu ⊢
  constructor <;> linarith only [hl, hu]

noncomputable def snapApproximation : Family :=
  ∑ n ∈ modeBox, single n ((((centerInt n.1 n.2.1 n.2.2 : ℚ) / scale : ℚ) : ℝ) : ℂ)

private theorem snapApproximation_coeff (n : Grid) :
    toRealSeq snapApproximation n =
      if n ∈ modeBox then ((((centerInt n.1 n.2.1 n.2.2 : ℚ)/scale : ℚ) : ℝ) : ℂ)
      else 0 := by
  rw [snapApproximation, toRealSeq_finset_sum]
  simp only [toRealSeq_single]
  simp

private theorem diff_coeff (n : Grid) :
    toRealSeq (approximation - snapApproximation) n =
      if n ∈ modeBox then ((centerDiff n : ℝ) : ℂ) else 0 := by
  rw [toRealSeq_sub, Pi.sub_apply, approximation_coeff, snapApproximation_coeff]
  split
  · simp only [centerDiff, Rat.cast_sub, Complex.ofReal_sub]
  · simp

theorem snapApproximation_error : ‖approximation-snapApproximation‖ ≤ 6/10^14 := by
  have hE : ‖approximation-snapApproximation‖ =
      ((∑ n ∈ modeBox, |centerDiff n| : ℚ) : ℝ) := by
    rw [norm_eq_tsum, tsum_eq_sum (s := modeBox) (fun n hn => by
        rw [norm_eq_abs_toReal_mul_weight, diff_coeff n, ite_eq_right hn, norm_zero, zero_mul]),
      Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [norm_eq_abs_toReal_mul_weight, diff_coeff n, ite_eq_left hn,
      WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]
  rw [hE]
  have hm : ((∑ n ∈ modeBox, |centerDiff n| : ℚ) : ℝ) ≤
      ((6/10^14 : ℚ) : ℝ) := Rat.cast_le.mpr centerSnapMass
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hm

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
