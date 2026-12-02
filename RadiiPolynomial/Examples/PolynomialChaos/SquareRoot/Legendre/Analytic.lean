import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Face

/-!
# Breden's Proposition 2.16

The same real Legendre series satisfies the coefficient error bound and evaluates
to the positive square root everywhere on the physical interval. Orthogonality
makes the values on the interval determine all of its coefficients.
-/

noncomputable section

namespace ChaosSquareRoot.Legendre

open RadiiPolynomial.Legendre (Series)

private theorem evaluate_root {x : CoeffSeries} (hx : ‖x - printedCenter‖ ≤ 0.074)
    (hSq : x * x = input) (s : ℝ) (hs : |s| ≤ 1) :
    Series.evaluate s hs x = Real.sqrt (ChaosSquareRoot.sourceInput s) := by
  have h := (Series.norm_evaluate_apply_le s hs (fun _ => le_rfl) (x - printedCenter)).trans hx
  rw [map_sub, Real.norm_eq_abs] at h
  have hpos : 0 ≤ Series.evaluate s hs x := by
    linarith [(abs_le.mp h).1, printedCenter_gap s hs]
  have hEval := congrArg (Series.evaluate s hs) hSq
  rw [map_mul, evaluate_input, ← sq] at hEval
  rw [← hEval, Real.sqrt_sq hpos]

/-- The positive square root has exactly one absolutely summable real Legendre
series within `0.074` of the Table 1 center in the sum of absolute coefficient
errors. -/
theorem proposition_2_16 :
    ∃! x : CoeffSeries, ‖x - printedCenter‖ ≤ 0.074 ∧
      ∀ s (hs : |s| ≤ 1), Series.evaluate s hs x = Real.sqrt (ChaosSquareRoot.sourceInput s) := by
  obtain ⟨x, hx, hSq, _, _⟩ := root_with_error
  have hRadius : ‖x - printedCenter‖ ≤ 0.074 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hPhysical := evaluate_root hRadius hSq
  refine ⟨x, ⟨hRadius, hPhysical⟩, ?_⟩
  intro y hy
  exact Series.evaluate_ext fun s hs => (hy.2 s hs).trans (hPhysical s hs).symm

end ChaosSquareRoot.Legendre
