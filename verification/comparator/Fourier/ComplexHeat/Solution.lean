import Paper
import RadiiPolynomial.Examples.Fourier.ComplexHeat.Face

namespace ComplexHeatComparator

/-- The independent initial data, joins, Fourier rows and endpoint quantities
agree by definition with those of the maintained contour theorem. -/
theorem contour_endpoints : ContourGoal :=
  RadiiPolynomial.Examples.Fourier.ComplexHeat.heat_contour_solution

end ComplexHeatComparator
