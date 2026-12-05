import RadiiPolynomial.Applications.PowerSeries.Equation

/-! # Finite inputs for a one-sided power-series Newton validation

These definitions interpret the candidate independently of the cost calculation
and of a passing validation result.
-/
namespace RadiiPolynomial

/-- A finite proposal. Missing array entries are zero. The size and nonsingular
tail conditions needed for validation are checked at use. -/
structure SeriesNewton where
  N : ℕ
  centerCoeffs : Array ℚ
  inverseCols : Fin (N + 1) → Array ℚ

/-- Combining a problem, proposal and rational weight prepares the row
calculation once, independently of the radius or outward cost estimates. -/
structure SeriesPolynomialTest where
  equation : SeriesPolynomial
  candidate : SeriesNewton
  νq : ℚ

/-- The decoded centre of a Newton proposal, independently of any equation. -/
noncomputable def SeriesNewton.center (b : SeriesNewton) (ν : PosReal) : l1Weighted ν :=
  l1Weighted.ofRatArray b.centerCoeffs

namespace SeriesPolynomialTest

def weight (d : SeriesPolynomialTest) (hw : 0 < d.νq) : PosReal := ⟨d.νq, by exact_mod_cast hw⟩

end SeriesPolynomialTest
end RadiiPolynomial
