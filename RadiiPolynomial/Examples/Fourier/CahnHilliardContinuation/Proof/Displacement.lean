import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.InverseWitness
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.BetaRealize
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.LapRealize
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CubicRealize
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FrequencyRounding

/-! The concrete displacement budget about the original order-24 decoded
center, with the exact signed arithmetic witness transferred back. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

theorem preconditionedG_displacement : ‖preconditionedG approximation‖ ≤ 0.0000112 := by
  apply actual_displacement_of_reference beta_norm_bound
  rw [← raw_realization_of_arrays lapChart_realizes (betaChart_realizes beta_rect)]
  exact snappedInverse_rawWitness_bound

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
