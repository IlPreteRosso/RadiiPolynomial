import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQLocality
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ReaderAssembly
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

theorem observed_pair_from_two_sums
    (gravity : pqMassSq .gravityCase ≤ (1029/10000:ℝ)^2)
    (capillary : pqMassSq .capillaryCase ≤ (277/10000:ℝ)^2) :
    ObservedWhithamPair := by
  apply observed_whitham_pair_of_pq
  intro w x he _hr
  apply pq_norm_of_mass w _ _ _ x he
  · cases w <;> norm_num [assemblyPQCap]
  · cases w with
    | gravityCase => exact gravity.trans (by norm_num [assemblyPQCap])
    | capillaryCase => exact capillary.trans (by norm_num [assemblyPQCap])

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
