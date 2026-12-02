import Paper
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Analytic
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Analytic

noncomputable section

namespace BredenTable1

open RadiiPolynomial (WeightedScalar unitWeight)
open RadiiPolynomial.Legendre (Series)

private theorem input_eq (t : ℝ) : input t = ChaosSquareRoot.sourceInput t := by
  norm_num [input, P₅, ChaosSquareRoot.sourceInput, RadiiPolynomial.Legendre.evalRecurrence,
    ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  ring

private theorem center_eq (t : ℝ) : center t = ChaosSquareRoot.sourceCenter t := by
  norm_num [center, P₂, P₃, P₄, P₅, ChaosSquareRoot.sourceCenter, ChaosSquareRoot.printedCenterCoeffs,
    RadiiPolynomial.Legendre.evalRecurrence, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  ring

private def seriesEquiv : ChaosSquareRoot.Legendre.CoeffSeries ≃ LegendreSequence where
  toFun x := ⟨x.coeff, by simpa only [Real.norm_eq_abs] using x.summable_norm_coeff⟩
  invFun a := Series.ofCarrier ⟨⟨fun n => WeightedScalar.ofReal (w := unitWeight) (a.val n), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, WeightedScalar.norm_ofReal, unitWeight, mul_one,
      Real.norm_eq_abs] using a.property⟩⟩
  left_inv x := Series.ext fun _ => rfl
  right_inv a := Subtype.ext rfl

private theorem seriesEquiv_coeff (x : ChaosSquareRoot.Legendre.CoeffSeries) (n : ℕ) :
    (seriesEquiv x).val n = x.coeff n := rfl

private theorem centerCoeff_eq (n : ℕ) :
    ChaosSquareRoot.Legendre.printedCenter.coeff n = centerCoeff n := by
  rw [ChaosSquareRoot.Legendre.printedCenter_coeff, centerCoeff]
  split
  · rename_i hn
    interval_cases n <;> norm_num [ChaosSquareRoot.printedCenterCoeffs]
  · simp_all

private theorem norm_sub_printed (x : ChaosSquareRoot.Legendre.CoeffSeries) :
    ‖x - ChaosSquareRoot.Legendre.printedCenter‖ = ∑' n, |(seriesEquiv x).val n - centerCoeff n| := by
  rw [Series.norm_eq_tsum]
  apply tsum_congr
  intro n
  rw [Series.coeff_sub, centerCoeff_eq]
  simp only [seriesEquiv_coeff, unitWeight, mul_one, Real.norm_eq_abs]

private theorem evaluation_eq (x : ChaosSquareRoot.Legendre.CoeffSeries)
    (t : ℝ) (ht : |t| ≤ 1) :
    Series.evaluate t ht x = legendreSeries (seriesEquiv x) t := by
  rw [Series.evaluate_apply, legendreSeries]
  simp only [seriesEquiv_coeff, Algebra.algebraMap_self_apply, legendreAtom,
    RadiiPolynomial.Legendre.evalRecurrence_eq_shiftedLegendre]

theorem legendre_coefficient_enclosure :
    ∃! a : LegendreSequence,
      (∑' n, |a.val n - centerCoeff n|) ≤ 0.074 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, legendreSeries a t = Real.sqrt (input t) := by
  refine (seriesEquiv.existsUnique_congr ?_).mp ChaosSquareRoot.Legendre.proposition_2_16
  intro x
  rw [norm_sub_printed]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hx t ht
    rw [← evaluation_eq x t (abs_le.mpr ht), input_eq]
    exact hx t (abs_le.mpr ht)
  · intro hx t ht
    rw [evaluation_eq x t ht, ← input_eq]
    exact hx t (abs_le.mp ht)

theorem pointwise_enclosure :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.sqrt (input t) - center t| ≤ 0.074 := by
  intro t ht
  rw [input_eq, center_eq]
  exact ChaosSquareRoot.Analytic.table1_uniform_square_root_enclosure t ht

theorem mean_enclosure :
    |uniformMean (fun t => Real.sqrt (input t)) - 1.397466142483791| ≤ 0.074 := by
  simpa only [input_eq, uniformMean, ChaosSquareRoot.Analytic.uniformMean] using
    ChaosSquareRoot.Analytic.table1_uniform_mean_enclosure

end BredenTable1
