import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Realization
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

section
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [Algebra ℚ A]
  (f : CoeffSeries →A[ℝ] A)

private theorem map_array {m : ℕ} (v : Fin m → ℚ) :
    f (Series.decode ⟨m, v⟩) =
      ∑ i : Fin m, v i • evalRecurrence (f (Series.atom 1)) i.val := by
  rw [Series.map_row, DegreeRow.decode, FiniteSynthesis.eval, Finset.sum_range]
  exact Finset.sum_congr rfl (fun i _ => by
    simp only [DegreeRow.coeff, dite_eq_left i.isLt, Fin.eta, Rat.cast_smul_eq_qsmul ℝ])

/-- Read the six signed center entries at the image of the degree-one atom. -/
theorem map_printedCenter : f printedCenter = sourceCenter (f (Series.atom 1)) := by
  change f (Series.decode centerData) = _
  rw [centerData, map_array]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero,
    Fin.val_succ, sourceCenter, neg_smul, sub_neg_eq_add, add_assoc]
  rfl

/-- Read the sparse input at the same generator. -/
theorem map_input : f input = sourceInput (f (Series.atom 1)) := by
  change f (Series.decode inputData) = _
  rw [inputData, map_array]
  have h : evalRecurrence (f (Series.atom 1)) 0 = 1 := rfl
  norm_num [Fin.sum_univ_succ, printedInputCoeffs, sourceInput, h, Algebra.smul_def]
  rw [map_ofNat]
  ring

end

/-- The gap from the scalar center component is large enough for the closed ball.
The remainder need not have zero constant coefficient after a change of basis. -/
theorem center_remainder :
    (0.074 : ℝ) + ‖printedCenter - (centerData.coeff 0 : ℝ) • (1 : CoeffSeries)‖ <
      (centerData.coeff 0 : ℝ) := by
  have he : Series.decode centerTailData =
      printedCenter - (centerData.coeff 0 : ℝ) • (1 : CoeffSeries) := by
    change DegreeRow.decode Series.atom
      (centerData.subtract ((DegreeRow.const 1).scale (centerData.coeff 0))) = _
    rw [DegreeRow.decode_subtract, DegreeRow.decode_scale, DegreeRow.decode_const,
      Rat.cast_one, one_smul]
    rfl
  rw [← he]
  change (0.074 : ℝ) + ‖decode centerTailData‖ < _
  rw [norm_decode_eq_mass]
  have h := (Rat.cast_lt (K := ℝ)).2 numeric_caps.2.2.2
  push_cast at h
  linarith

/-- The center evaluates above the certification radius throughout the interval. -/
theorem printedCenter_gap (s : ℝ) (hs : |s| ≤ 1) :
    (0.074 : ℝ) < Series.evaluate s hs printedCenter := by
  have h := Series.norm_evaluate_apply_le s hs (fun _ => le_rfl)
    (printedCenter - (centerData.coeff 0 : ℝ) • 1)
  rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, Real.norm_eq_abs] at h
  linarith only [center_remainder, (abs_le.mp h).1]

/-- Evaluating the marked Legendre input gives the polynomial under the square root. -/
theorem evaluate_input (s : ℝ) (hs : |s| ≤ 1) :
    Series.evaluate s hs input = ChaosSquareRoot.sourceInput s := by
  rw [map_input, Series.evaluate_atom]
  rfl

/-- The same signed row gives the printed polynomial under real evaluation. -/
theorem evaluate_printedCenter (s : ℝ) (hs : |s| ≤ 1) :
    Series.evaluate s hs printedCenter = ChaosSquareRoot.sourceCenter s := by
  rw [map_printedCenter, Series.evaluate_atom]
  rfl

end ChaosSquareRoot.Legendre
