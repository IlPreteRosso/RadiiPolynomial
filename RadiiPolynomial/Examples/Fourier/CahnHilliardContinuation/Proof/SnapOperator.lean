import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapBounds
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RationalTable

/-! The snapped finite inverse and its rational-frequency tail as a bounded
perturbation of the real-frequency decoded inverse. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def piSquareQ : ℝ := (piSquareNum : ℝ)/scale

theorem piSquareQ_ge_one : 1 ≤ piSquareQ := by norm_num [piSquareQ, piSquareNum, scale]

theorem piSquareQ_lt_sixteen : piSquareQ < 16 := by norm_num [piSquareQ, piSquareNum, scale]

private theorem piSquare_ge_one : 1 ≤ Real.pi^2 := by
  have h : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2

theorem intSquare_ge_one (k : ℤ) (hk : k ≠ 0) : 1 ≤ (k : ℝ)^2 := by
  have h : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h
  simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2

def reciprocalDifference (k : ℤ) : ℝ :=
    (-(Real.pi^2 * (k:ℝ)^2))⁻¹ - (-(piSquareQ * (k:ℝ)^2))⁻¹

private theorem recip_diff_le (k : ℤ) (hk : k ≠ 0) :
    |reciprocalDifference k| ≤ 1/10^12 := by
  have hk' := intSquare_ge_one k hk
  have hπ := piSquare_ge_one
  have hq := piSquareQ_ge_one
  have hpos : 0 < Real.pi^2*piSquareQ*(k:ℝ)^2 := by positivity
  have hden : 1 ≤ Real.pi^2*piSquareQ*(k:ℝ)^2 := by
    have h : (1:ℝ)*1*1 ≤ Real.pi^2*piSquareQ*(k:ℝ)^2 :=
      mul_le_mul (mul_le_mul hπ hq (by norm_num) (by positivity))
        hk' (by norm_num) (by positivity)
    simpa only [mul_one] using h
  have he : reciprocalDifference k =
      (Real.pi^2 - piSquareQ)/(Real.pi^2*piSquareQ*(k:ℝ)^2) := by
    have h₁ : piSquareQ ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    have h₂ : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    unfold reciprocalDifference
    field_simp [Real.pi_ne_zero, h₁, h₂]
    ring
  rw [he, abs_div, abs_of_pos hpos]
  have h₀ : |Real.pi^2-piSquareQ| ≤ 1/10^12 := realPiSquare_error
  calc
    _ ≤ (1/10^12)/(Real.pi^2*piSquareQ*(k:ℝ)^2) :=
      div_le_div_of_nonneg_right h₀ hpos.le
    _ ≤ 1/10^12 := div_le_self (by positivity) hden

def headDiffAt (j : ℕ) (n : Grid) : ℚ :=
  (inverseCoefficient n.1.natAbs j n.2.1.natAbs n.2.2.natAbs -
    (inverseInt n.1.natAbs j n.2.1 n.2.2 : ℚ) / scale) / (if j=0 then 1 else 2)

def headCorrection (j : ℕ) : Family := ofRationalTable modeBox (headDiffAt j)

theorem headCorrection_bound (j : ℕ) (hj : j ≤ 20) :
    ‖headCorrection j‖ ≤ 7/10^14 := by
  rw [headCorrection, ofRationalTable_norm]
  have h : ((∑ n ∈ modeBox, |headDiffAt j n| : ℚ) : ℝ) ≤ ((7/10^14 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (inverseSnapMass ⟨j, by omega⟩)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

def correctionColumn (j : Grid) : Family :=
  if j.1.natAbs ≤ 20 then headCorrection j.1.natAbs * familyAtom (0,j.2)
  else single j ((reciprocalDifference j.1 : ℝ) : ℂ)

theorem correctionColumn_bound (j : Grid) : ‖correctionColumn j‖ ≤ 107/10^14 := by
  unfold correctionColumn
  split_ifs with h
  · calc
      ‖headCorrection j.1.natAbs * familyAtom (0,j.2)‖ ≤ ‖headCorrection j.1.natAbs‖ := by
        simpa only [norm_familyAtom, mul_one] using norm_mul_le (headCorrection j.1.natAbs) (familyAtom (0,j.2))
      _ ≤ 7/10^14 := headCorrection_bound _ h
      _ ≤ 107/10^14 := by norm_num
  · have hj : j.1 ≠ 0 := by intro he; simp [he] at h
    rw [norm_single, WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact (recip_diff_le _ hj).trans (by norm_num)

def inverseCorrection : Family →L[ℂ] Family :=
  liftCLM correctionColumn (107/10^14) fun j => by
    rw [WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one]
    exact correctionColumn_bound j

def snappedInverse : Family →L[ℂ] Family := regeneratedInverse - inverseCorrection

theorem snappedInverse_error : ‖regeneratedInverse-snappedInverse‖ ≤ 107/10^14 := by
  rw [snappedInverse, sub_sub_cancel]
  apply ContinuousLinearMap.opNorm_le_bound
  · norm_num
  · exact norm_liftCLM_apply_le _ _ _

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
