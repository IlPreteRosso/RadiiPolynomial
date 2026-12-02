import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Algebra
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Numbers

/-!
# Bounds in the original Legendre coefficient norm

The decoder preserves the actual Gaunt product and the unweighted sum norm on
the finite data. This transfers the rational checks to the real Legendre algebra.
-/

noncomputable section

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial (unitWeight)
open RadiiPolynomial.Legendre (Series evalRecurrence gaunt gaunt_eq_zero_of_add_lt)

/-- Real Legendre series with the sum of absolute coefficients as norm. -/
abbrev CoeffSeries := Series ℝ (unitWeight (M := ℕ))

private abbrev atom (n : ℕ) : CoeffSeries := Series.atom n

private def decode (a : Coefficients) : CoeffSeries :=
  ∑ k ∈ Finset.range a.size, (a.coeff k : ℝ) • atom k

private theorem coeff_decode (a : Coefficients) (k : ℕ) :
    (decode a).coeff k = (a.coeff k : ℝ) := by
  simp only [decode, Series.coeff_finset_sum, Series.coeff_smul, Series.coeff_atom,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k < a.size
  · simp [hk]
  · simp [hk, a.coeff_of_le (Nat.le_of_not_lt hk)]

private theorem decode_one : decode oneData = 1 := by
  simp [decode, oneData, Coefficients.coeff]
  rfl

private theorem decode_subtract (a b : Coefficients) :
    decode (a.subtract b) = decode a - decode b := by
  apply Series.ext
  intro k
  simp [coeff_decode]

private theorem decode_scale (q : ℚ) (a : Coefficients) :
    decode (a.scale q) = (q : ℝ) • decode a := by
  apply Series.ext
  intro k
  simp [coeff_decode]

private theorem norm_decode_eq_mass (a : Coefficients) : ‖decode a‖ = (a.mass : ℝ) := by
  rw [Series.norm_eq_tsum, tsum_eq_sum (s := Finset.range a.size), Coefficients.mass, Rat.cast_sum]
  · simp only [coeff_decode, unitWeight, mul_one, Real.norm_eq_abs, Rat.cast_abs]
  · intro k hk
    rw [coeff_decode, a.coeff_of_le (Nat.le_of_not_lt fun h => hk (Finset.mem_range.mpr h))]
    simp

private theorem coeff_atom_mul (m n k : ℕ) :
    (atom m * atom n).coeff k = (gaunt m n k : ℝ) := by
  rw [Series.atom_mul]
  simp only [Series.coeff_finset_sum, Series.coeff_smul, Series.coeff_atom,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k < m + n + 1
  · simp [hk]
  · have hz := gaunt_eq_zero_of_add_lt (show m + n < k by omega)
    simp [hk, hz]

private theorem decode_product (a b : Coefficients) :
    decode (a.product b) = decode a * decode b := by
  apply Series.ext
  intro k
  rw [coeff_decode, Coefficients.coeff_product]
  simp only [decode, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Series.coeff_finset_sum, Series.coeff_smul, coeff_atom_mul, Rat.cast_sum, Rat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The printed center in the real, unweighted Legendre algebra. -/
abbrev printedCenter : CoeffSeries := decode centerData

/-- The printed approximate inverse, with multiplication in the Legendre algebra. -/
abbrev inverse : CoeffSeries := decode inverseData

/-- The input polynomial as a finite Legendre coefficient series. -/
abbrev input : CoeffSeries := decode inputData

/-- Read the certified center as the six printed coefficients followed by zeros. -/
theorem printedCenter_coeff (k : ℕ) :
    printedCenter.coeff k = if hk : k < 6 then (printedCenterCoeffs ⟨k, hk⟩ : ℝ) else 0 := by
  rw [coeff_decode]
  by_cases hk : k < 6 <;> simp [centerData, Coefficients.coeff, hk]

/-- The checked rational masses bound the actual preconditioned residual,
derivative defect and approximate inverse in the Legendre algebra. -/
theorem actual_bounds :
    ‖inverse * (printedCenter * printedCenter - input)‖ ≤ (0.0651 : ℝ) ∧
    ‖1 - 2 * inverse * printedCenter‖ ≤ (0.07545 : ℝ) ∧
    ‖inverse‖ ≤ (0.5919 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← decode_product, ← decode_subtract, ← decode_product, ← residualData, norm_decode_eq_mass]
    have h := (Rat.cast_le (K := ℝ)).2 numeric_caps.1
    norm_num at h ⊢
    exact h
  · rw [show (2 : CoeffSeries) * inverse * printedCenter = (2 : ℝ) • (inverse * printedCenter) by
      rw [two_mul, add_mul, two_smul]]
    rw [← decode_one, ← decode_product]
    change ‖decode oneData - ((2 : ℚ) : ℝ) • decode (inverseData.product centerData)‖ ≤ _
    rw [← decode_scale, ← decode_subtract, ← defectData, norm_decode_eq_mass]
    have h := (Rat.cast_le (K := ℝ)).2 numeric_caps.2.1
    norm_num at h ⊢
    exact h
  · rw [norm_decode_eq_mass]
    have h := (Rat.cast_le (K := ℝ)).2 numeric_caps.2.2.1
    norm_num at h ⊢
    exact h

/-- The center evaluates above the certification radius throughout the interval. -/
theorem printedCenter_gap (s : ℝ) (hs : |s| ≤ 1) :
    (0.074 : ℝ) < Series.evaluate s hs printedCenter := by
  have h := Series.norm_evaluate_apply_le s hs (fun _ => le_rfl) (decode centerTailData)
  have hEval : Series.evaluate s hs (decode centerTailData) =
      Series.evaluate s hs printedCenter - (centerData.coeff 0 : ℝ) := by
    rw [centerTailData, decode_subtract, decode_scale, decode_one, map_sub, map_smul,
      map_one, smul_eq_mul, mul_one]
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
    · rw [Coefficients.coeff_of_le _ (show inputData.size ≤ k from Nat.le_of_not_lt hk)]
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 5 by omega]
  have hP0 : evalRecurrence s 0 = 1 := rfl
  have hP1 : evalRecurrence s 1 = s := rfl
  simp only [input, decode, map_sum, map_smul, Series.evaluate_atom, Algebra.algebraMap_self_apply]
  norm_num [show inputData.size = 6 from rfl, Finset.sum_range_succ, hc, hP0, hP1,
    ChaosSquareRoot.sourceInput, Rat.smul_def, smul_eq_mul]
  ring

end ChaosSquareRoot.Legendre
