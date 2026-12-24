import Paper

namespace LessardLorenz84

/-- Section 2.4 of the notes, with the three segments joined: one smooth curve of equilibria over
`[0.8, 0.925]`. At each parameter its value is the only equilibrium in the closed ball about the
point of the polygon, and it lies in the open ball. -/
theorem lorenz84_branch : ∃ g : ℝ → Fin 3 → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc 0.8 0.925) ∧
    ∀ k : Fin 3, ∀ l ∈ Set.Icc (node k.castSucc) (node k.succ),
      F l (g l) = 0 ∧ g l ∈ Metric.ball (centre k l) (rad k) ∧
      ∀ y ∈ Metric.closedBall (centre k l) (rad k), F l y = 0 → y = g l := by
  sorry

end LessardLorenz84
