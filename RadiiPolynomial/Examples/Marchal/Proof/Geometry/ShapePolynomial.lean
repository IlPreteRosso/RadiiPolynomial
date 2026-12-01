import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeClaim
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial Polynomial.Chebyshev
theorem center_area_upper : NegativeShape sineY sineZ scaleNat :=
  negative_shape_from_nodes sineY sineZ wrCoefficient scaleNat actual_shape_nodes (And.right (And.right actual_shape_budget))
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
