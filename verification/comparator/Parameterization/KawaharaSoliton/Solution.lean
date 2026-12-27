import Paper
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Analytic

namespace CadiotLessardNaveKawahara

theorem kawahara_even_soliton : ∃ u : ℝ → ℝ,
    ContDiff ℝ 4 u ∧ Function.Even u ∧ u ≠ 0 ∧
    (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k u)) ∧
    (∀ x : ℝ, L u x + (lam3 : ℝ) * u x ^ 2 = 0) ∧
    (∀ w : ℝ → ℝ, ContDiff ℝ 4 w →
      (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k w)) →
      (∀ x : ℝ, DF u w x = 0) →
      ∃ a : ℝ, ∀ x : ℝ, w x = a * deriv u x) ∧
    (∃ (nu : ℝ) (v : ℝ → ℝ), |nu - (nuCentre : ℝ)| ≤ (nuTol : ℝ) ∧
      ContDiff ℝ 4 v ∧ Function.Even v ∧ v ≠ 0 ∧ TendsToZero v ∧
      ∀ x : ℝ, DF u v x = nu * v x) :=
  RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.kawahara_even_soliton

end CadiotLessardNaveKawahara
