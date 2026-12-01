import Paper

namespace BredenTable1

/-- The error bound on the entire physical interval from Proposition 2.16. -/
theorem pointwise_enclosure :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.sqrt (input t) - center t| ≤ 0.074 := by
  sorry

/-- The bound on the expectation for the uniform law from Remark 2.17. -/
theorem mean_enclosure :
    |uniformMean (fun t => Real.sqrt (input t)) - 1.397466142483791| ≤ 0.074 := by
  sorry

end BredenTable1
