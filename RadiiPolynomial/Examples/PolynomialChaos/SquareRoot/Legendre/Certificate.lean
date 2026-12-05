import RadiiPolynomial.Analysis.SequenceSpace.Legendre.FiniteData
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Numbers
import RadiiPolynomial.Certification.Algebra.SquareRootData

/-!
# Bounds in the original Legendre coefficient norm

The decoder preserves the actual Gaunt product and the unweighted sum norm on
the finite data. This transfers the rational checks to the real Legendre algebra.
-/

noncomputable section

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial
open RadiiPolynomial.Legendre (Series evalRecurrence)

/-- Real Legendre series with the sum of absolute coefficients as norm. -/
abbrev CoeffSeries := Series ℝ (unitWeight (M := ℕ))

private abbrev decode (a : DegreeRow) : CoeffSeries := Series.decode a

private theorem norm_decode_eq_mass (a : DegreeRow) : ‖decode a‖ = (a.mass : ℝ) := by
  simpa [DegreeRow.mass, FiniteSynthesis.mass] using
    Series.norm_decode_eq_mass (w := unitWeight) a (fun _ => 1) (fun _ => Rat.cast_one)

/-- The printed center in the real, unweighted Legendre algebra. -/
abbrev printedCenter : CoeffSeries := decode centerData

/-- The printed approximate inverse, with multiplication in the Legendre algebra. -/
abbrev inverse : CoeffSeries := decode inverseData

/-- The input polynomial as a finite Legendre coefficient series. -/
abbrev input : CoeffSeries := decode inputData

/-- Read the certified center as the six printed coefficients followed by zeros. -/
theorem printedCenter_coeff (k : ℕ) :
    printedCenter.coeff k = if hk : k < 6 then (printedCenterCoeffs ⟨k, hk⟩ : ℝ) else 0 := by
  rw [Series.coeff_decode]
  by_cases hk : k < 6 <;> simp [centerData, DegreeRow.coeff, hk]

/-- The checked rational masses bound the actual preconditioned residual,
derivative defect and approximate inverse in the Legendre algebra. -/
theorem actual_bounds :
    ‖inverse * (printedCenter * printedCenter - input)‖ ≤ (0.0651 : ℝ) ∧
    ‖1 - 2 * inverse * printedCenter‖ ≤ (0.07545 : ℝ) ∧
    ‖inverse‖ ≤ (0.5919 : ℝ) := by
  apply SquareRoot.bounds_of_exactDecoder (Series.exactDecoder (w := unitWeight))
    inverseData centerData inputData
  · change ‖decode residualData‖ ≤ _
    rw [norm_decode_eq_mass]
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 numeric_caps.1
  · change ‖decode defectData‖ ≤ _
    rw [norm_decode_eq_mass]
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 numeric_caps.2.1
  · rw [norm_decode_eq_mass]
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 numeric_caps.2.2.1

/-- The center evaluates above the certification radius throughout the interval. -/
theorem printedCenter_gap (s : ℝ) (hs : |s| ≤ 1) :
    (0.074 : ℝ) < Series.evaluate s hs printedCenter := by
  have h := Series.norm_evaluate_apply_le s hs (fun _ => le_rfl) (decode centerTailData)
  have hEval : Series.evaluate s hs (decode centerTailData) =
      Series.evaluate s hs printedCenter - (centerData.coeff 0 : ℝ) := by
    change Series.evaluate s hs (DegreeRow.decode
      (Series.atom (w := unitWeight))
      (centerData.subtract ((DegreeRow.const 1).scale (centerData.coeff 0)))) = _
    rw [DegreeRow.decode_subtract, DegreeRow.decode_scale, DegreeRow.decode_const]
    norm_num only [Rat.cast_one, one_smul]
    change Series.evaluate s hs (printedCenter - (centerData.coeff 0 : ℝ) • 1) = _
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
  have hMass : (0.074 : ℝ) < (centerData.coeff 0 : ℝ) - ‖decode centerTailData‖ := by
    rw [norm_decode_eq_mass]
    have hc := (Rat.cast_lt (K := ℝ)).2 numeric_caps.2.2.2
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  rw [hEval, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1]

/-- Evaluating the marked Legendre input gives the polynomial under the square root. -/
theorem evaluate_input (s : ℝ) (hs : |s| ≤ 1) :
    Series.evaluate s hs input = ChaosSquareRoot.sourceInput s := by
  have hc (k : ℕ) : inputData.coeff k =
      if k = 0 then 2 else if k = 1 then -1 else if k = 5 then -1/2 else 0 := by
    by_cases hk : k < 6
    · interval_cases k <;> rfl
    · rw [DegreeRow.coeff_of_le _ (show inputData.size ≤ k from Nat.le_of_not_lt hk)]
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 5 by omega]
  have hP0 : evalRecurrence s 0 = 1 := rfl
  have hP1 : evalRecurrence s 1 = s := rfl
  simp only [input, decode, Series.decode, DegreeRow.decode, FiniteSynthesis.eval, map_sum, map_smul, Series.evaluate_atom, Algebra.algebraMap_self_apply]
  norm_num [show inputData.size = 6 from rfl, Finset.sum_range_succ, hc, hP0, hP1,
    ChaosSquareRoot.sourceInput, Rat.smul_def, smul_eq_mul]
  ring

end ChaosSquareRoot.Legendre
