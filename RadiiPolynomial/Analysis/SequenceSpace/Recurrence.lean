import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basis
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Construction
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Dual
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Families
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Legendre
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.PolynomialColumns
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Realization

/-!
# Products from a normalized symmetric recurrence

With c₀ = 0 and every 1 − cₙ nonzero, the finite polynomial basis and
Linearization.coeff are determined by the coordinate row. No signs or weights
enter that calculation. The exact weighted test is product_bound_iff.

For contractive multiplication choose Model.ofColumnBound, Model.ofNonnegative,
Model.ofRow, Model.ofParity or Model.ofComparison according to the available
data. Model.geometric specializes the monotone construction. The constructors do
not require the optional witness characterization in Linearization.Dual.
For just the two direct sign criteria, import Recurrence.Construction.

Keep series in M.Series through generic algebra operations. The underlying
space can carry a different product. Interval realization and bounded division
have separate hypotheses. See docs/recurrence.md for the derivations and examples.
-/
