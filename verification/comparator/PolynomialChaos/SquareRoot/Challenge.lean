import Paper

namespace BredenTable1

/-- Proposition 2.16 in the original Legendre norm and on the full physical interval. -/
theorem legendre_coefficient_enclosure :
    ∃! a : LegendreSequence,
      (∑' n, |a.val n - centerCoeff n|) ≤ 0.074 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, legendreSeries a t = Real.sqrt (input t) := by
  sorry

/-- The error bound on the entire physical interval from Proposition 2.16. -/
theorem pointwise_enclosure :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.sqrt (input t) - center t| ≤ 0.074 := by
  sorry

/-- The bound on the expectation for the uniform law from Remark 2.17. -/
theorem mean_enclosure :
    |uniformMean (fun t => Real.sqrt (input t)) - 1.397466142483791| ≤ 0.074 := by
  sorry

end BredenTable1
