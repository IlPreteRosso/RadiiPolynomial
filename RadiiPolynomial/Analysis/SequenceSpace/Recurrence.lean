import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basis
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Families
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Legendre

/-!
# Products from a normalized recurrence

Assume 0 = c₀ ≤ c₁ ≤ … ≤ 1/2. Use `Recurrence.exists_product` for positive,
nondecreasing submultiplicative weights
or `Recurrence.geometric_product` for νⁿ with ν ≥ 1. The product is explicit on
`WeightedBasis.Space`. Its unit and generator determine bounded associative
multiplication for this recurrence.

`Recurrence.IsProduct.observe` constructs an interval character. For the distinct
problem of solving f = a + x y, `Recurrence.IsProduct.hasBoundedDivision_iff`
gives the exact geometric criterion. See docs/recurrence.md for the inputs,
normalization and example.
-/
