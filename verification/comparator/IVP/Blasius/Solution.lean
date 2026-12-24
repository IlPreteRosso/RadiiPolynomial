import Paper
import RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Analytic

namespace CostinTanveerBlasius

theorem blasius_approximation : ∃ F dF ddF dddF : ℝ → ℝ,
    IsBlasiusSolution F dF ddF dddF ∧
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) :=
  RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.blasius_approximation

theorem blasius_every_solution {F dF ddF dddF : ℝ → ℝ} (h : IsBlasiusSolution F dF ddF dddF) :
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) :=
  RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.blasius_every_solution h

end CostinTanveerBlasius
