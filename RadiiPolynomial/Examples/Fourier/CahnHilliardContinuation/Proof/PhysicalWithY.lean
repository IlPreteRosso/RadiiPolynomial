import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.Displacement
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.ConcreteReduction

/-! The ordinary physical return now consumes the exact displacement proof. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Set

set_option maxRecDepth 1024 in
theorem regenerated_physical_with_exact_Y
    (hg : ∀ u : CosineCoefficients, preconditionedG (u : Family) ∈ cosineSubspace)
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (hres : ∀ u : CosineCoefficients, CosineFamily (chartResidual (u : Family)))
    (hdet : Set.InjOn normalizedPreconditioner {w | CosineFamily w})
    (hZ : ‖ContinuousLinearMap.id ℝ CosineCoefficients - restrictDG hdg cosineCenter‖ ≤
      derivativeDefectBound) :
    ∃ u : CosineCoefficients, ‖(u : Family)-approximation‖ < radius ∧
      ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧ SteadyMode p (slice s (u : Family)) ∧
      |(∫ y in (0 : ℝ)..1, profile (slice s (u : Family)) y) -
        (∫ y in (0 : ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693 :=
  regenerated_physical_enclosure hg hdg hres hdet preconditionedG_displacement hZ

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
