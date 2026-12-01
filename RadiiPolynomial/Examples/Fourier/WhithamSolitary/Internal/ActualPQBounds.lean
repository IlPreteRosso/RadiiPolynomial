import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQAllRows
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQAssembly

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

noncomputable section

theorem actual_pq_mass (w : WaveCase) : pqMassSq w ≤ (pqCertifiedCap w)^2 :=
  pqMassSq_from_rows w (all_pq_row_checks w)

theorem gravity_pq_mass : pqMassSq .gravityCase ≤ (1029/10000 : ℝ)^2 :=
  actual_pq_mass .gravityCase

theorem capillary_pq_mass : pqMassSq .capillaryCase ≤ (277/10000 : ℝ)^2 :=
  actual_pq_mass .capillaryCase

end
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
