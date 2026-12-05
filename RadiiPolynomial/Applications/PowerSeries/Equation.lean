import RadiiPolynomial.Algebra.Polynomial.CompPoly.Univariate
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray

/-! # A polynomial equation on a marked power-series algebra

The variable ranges over the complete coefficient space. The finite forcing
has an exact interpretation at every positive weight. An algebra homomorphism
realizes the raw law independently of any solver, return matrix or ball.
-/
open MvPolyBridge
namespace RadiiPolynomial

/-- A polynomial equation P(x) = c(t). The coefficient array denotes its exact
finite forcing and can be interpreted at any positive weight. -/
structure SeriesPolynomial where
  polynomial : CompPoly 1
  forcingCoeffs : Array ℚ

namespace SeriesPolynomial

/-- The exact forcing, centre-independent and interpreted in the chosen state. -/
noncomputable def forcing (e : SeriesPolynomial) (ν : PosReal) : l1Weighted ν :=
  l1Weighted.ofRatArray e.forcingCoeffs

/-- The exact polynomial residual in the chosen coefficient algebra. -/
noncomputable def residual (e : SeriesPolynomial) {ν : PosReal} (x : l1Weighted ν) :=
  CompPoly.polyMap e.polynomial (e.forcing ν) x

/-- Interpret the equation along any real-algebra map. This equality uses
multiplication and the scalar embedding. A bound on the observation is
needed separately when transporting numerical error. -/
theorem map_of_zero (e : SeriesPolynomial) {ν : PosReal} {x : l1Weighted ν}
    (hx : e.residual x = 0) {B : Type*} [CommRing B] [Algebra ℝ B]
    (φ : l1Weighted ν →ₐ[ℝ] B) :
    e.polynomial.evalBanach (fun _ => φ x) = φ (e.forcing ν) := by
  have hs : e.polynomial.evalBanach (fun _ => x) = e.forcing ν := sub_eq_zero.mp hx
  exact (CompPoly.map_evalBanach φ e.polynomial (fun _ => x)).symm.trans (congrArg φ hs)

/-- Real evaluation is a character throughout the admissible interval. -/
theorem eval_of_zero (e : SeriesPolynomial) {ν : PosReal} {x : l1Weighted ν}
    (hx : e.residual x = 0) {t : ℝ} (ht : |t| ≤ (ν : ℝ)) :
    e.polynomial.evalBanach (fun _ => l1Weighted.eval x t) = l1Weighted.eval (e.forcing ν) t := by
  have h := e.map_of_zero hx (l1Weighted.aeval_of_norm_le ν t ht).toAlgHom
  change e.polynomial.evalBanach (fun _ => (l1Weighted.aeval_of_norm_le ν t ht) x) =
    (l1Weighted.aeval_of_norm_le ν t ht) (e.forcing ν) at h
  simpa only [l1Weighted.aeval_of_norm_le_apply_real] using h

end SeriesPolynomial

end RadiiPolynomial
