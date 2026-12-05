import RadiiPolynomial.Certification.PowerSeries.Input
import RadiiPolynomial.Certification.Rational.NewtonBounds

/-! # Numerical inputs and the exact polynomial for Example 7.7 -/
open RadiiPolynomial MvPolyBridge
namespace Example77.Cert

def ā₀ : ℚ := 5774/10000
def ā₁ : ℚ := 8660/10000
def ā₂ : ℚ := -6495/10000
def lam0 : ℚ := 1/3
def ν_q : ℚ := 1/4
def r₀ : ℚ := 996/10000

def equation : SeriesPolynomial := ⟨.mul (.X 0) (.X 0), #[lam0, 1]⟩

def proposal : SeriesNewton where
  N := 2
  centerCoeffs := #[ā₀, ā₁, ā₂]
  inverseCols := ![#[8660/10000, -12990/10000, 29240/10000], #[0, 8660/10000, -12990/10000],
    #[0, 0, 8660/10000]]

def test : SeriesPolynomialTest := ⟨equation, proposal, ν_q⟩

/-- Outward bounds of the original numerical certificate. -/
def publishedBounds : NewtonBoundsQ := ⟨9/500, 2/1000, 46/100, 28/10⟩

end Example77.Cert
