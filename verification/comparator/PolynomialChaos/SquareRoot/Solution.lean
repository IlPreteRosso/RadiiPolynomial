import Paper
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Analytic

namespace BredenTable1

private theorem input_eq (t : ℝ) : input t = ChaosSquareRoot.sourceInput t := by
  norm_num [input, P₅, ChaosSquareRoot.sourceInput, RadiiPolynomial.Legendre.evalRecurrence,
    ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  ring

private theorem center_eq (t : ℝ) : center t = ChaosSquareRoot.sourceCenter t := by
  norm_num [center, P₂, P₃, P₄, P₅, ChaosSquareRoot.sourceCenter, RadiiPolynomial.Legendre.evalRecurrence,
    ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  ring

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
