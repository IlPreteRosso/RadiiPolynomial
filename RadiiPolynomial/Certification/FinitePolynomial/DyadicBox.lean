import RadiiPolynomial.Certification.FinitePolynomial.Interval
import LeanCert.Core.IntervalDyadic

/-!
# Dyadic descriptions of right-hand-side boxes

Rounding extends every coordinate interval outwards. Described real points
continue to satisfy containment, so a successful rational validation on the
result certifies the original exact problem as well.
-/

namespace RadiiPolynomial.Certification.FinitePolynomial

open LeanCert.Core

/-- Round the box endpoints outwards to the grid `2 ^ (-bits)`. -/
def Box.roundOut {n : ℕ} (bits : ℕ) (box : Box n) : Box n := fun i =>
  (IntervalDyadic.ofIntervalRat (box i) (-(bits : ℤ))).toIntervalRat

/-- Outward rounding preserves every exact point described by the box. -/
theorem Box.Contains.roundOut {n : ℕ} {box : Box n} {x : Fin n → ℝ}
    (hx : box.Contains x) (bits : ℕ) : (box.roundOut bits).Contains x :=
  hx.mono fun _ {_} h =>
    IntervalDyadic.mem_toIntervalRat.mpr
      (IntervalDyadic.mem_ofIntervalRat h (-(bits : ℤ)) (neg_nonpos.mpr (Int.natCast_nonneg bits)))

end RadiiPolynomial.Certification.FinitePolynomial
