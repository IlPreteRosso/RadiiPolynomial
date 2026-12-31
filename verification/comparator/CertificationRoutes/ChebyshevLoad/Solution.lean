import Paper
import RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad

namespace ChebyshevLoadCheck

/-- The expansion converges everywhere on the strip and can be integrated there. -/
theorem regularity {a : ℕ → ℝ} (ha : Admissible a) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun n : ℕ => a n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x)) ∧
    IntervalIntegrable (loadDensity a) MeasureTheory.volume (-1 : ℝ) 1 :=
  RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad.regularity ha

/-- The bound applies to every admissible infinite remainder. -/
theorem enclosure {a : ℕ → ℝ} (ha : Admissible a) :
    |load a - 17 / 30| ≤ 1 / 17500 :=
  RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad.enclosure ha

/-- Opposite signs of the sixth-degree coefficient realize the two extreme loads. -/
theorem endpoints :
    (∃ a, Admissible a ∧ load a = 17 / 30 - 1 / 17500) ∧
    (∃ a, Admissible a ∧ load a = 17 / 30 + 1 / 17500) :=
  RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad.endpoints

/-- The enclosure has width below the requested tolerance and no narrower interval works. -/
theorem optimal_width :
    (17 / 30 + 1 / 17500 : ℝ) - (17 / 30 - 1 / 17500) = 1 / 8750 ∧
    (1 / 8750 : ℝ) ≤ 1 / 5000 ∧
    ∀ lo hi : ℝ, (∀ a, Admissible a → load a ∈ Set.Icc lo hi) → 1 / 8750 ≤ hi - lo :=
  RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad.optimal_width

end ChebyshevLoadCheck
