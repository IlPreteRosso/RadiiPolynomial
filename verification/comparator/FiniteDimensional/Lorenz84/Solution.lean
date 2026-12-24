import Paper
import RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.Branch

namespace LessardLorenz84

theorem lorenz84_branch : ∃ g : ℝ → Fin 3 → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc 0.8 0.925) ∧
    ∀ k : Fin 3, ∀ l ∈ Set.Icc (node k.castSucc) (node k.succ),
      F l (g l) = 0 ∧ g l ∈ Metric.ball (centre k l) (rad k) ∧
      ∀ y ∈ Metric.closedBall (centre k l) (rad k), F l y = 0 → y = g l :=
  RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.lorenz84_branch

end LessardLorenz84
