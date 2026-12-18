import RadiiPolynomial.Examples.Fourier.GrayScott.Numbers
import RadiiPolynomial.Certification.Fourier.System.Checks

/-!
# The Gray–Scott certificate: the two decisions of the record

The two predicates of `Certification/Fourier/System/Checks.lean` on the record `leaf`, one
decision each. `Checks` holds the row-mix inverse, the mask, the exact inverses of the mixed
principal matrix and of the mixed symbol at `n = ±1`, the producer, the bands, the conjugate
symmetry, the row sums and the radii inequality; `ChunkChecks` holds the column masses, the
defect rows and the centre norms.
-/

namespace FourierGrayScott.Certificate

/-- The combination, producer, window, band, symmetry and radii checks of the record. -/
theorem checks : leaf.Checks := by decide +kernel

/-- The column masses, defect rows and centre norms of the record at its tables. -/
theorem chunkChecks : leaf.ChunkChecks := by decide +kernel

end FourierGrayScott.Certificate
