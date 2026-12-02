import RadiiPolynomial.Algebra.Polynomial.Legendre.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs

/-!
# Breden's square-root data

The six signed Legendre coefficients of the center and the six coefficients of
the approximate inverse are the exact decimals in Table 1 of arXiv:2203.02404.
The input coefficients give `2 − P₁ − P₅ / 2`.
-/

namespace ChaosSquareRoot

open RadiiPolynomial.Legendre (evalRecurrence)

/-- Table 1 center in ascending Legendre degree. -/
def printedCenterCoeffs : Fin 6 → ℚ :=
  ![1.397466142483791, -0.361966926543100, -0.034437671606020,
    -0.010225992059514, -0.025424456095587, -0.184395889766637]

/-- Table 1 approximate inverse in ascending Legendre degree. -/
def printedInverseCoeffs : Fin 6 → ℚ :=
  ![0.367312683971841, 0.100133468883877, 0.030295726801934,
    0.014887942068709, 0.023944696446413, 0.055318422290860]

/-- The six coefficients of the input polynomial in Proposition 2.16. -/
def printedInputCoeffs : Fin 6 → ℚ :=
  ![2, -1, 0, 0, 0, -1/2]

/-- The center printed in Table 1, retaining the printed decimals exactly. -/
def sourceCenter {A : Type*} [One A] [Mul A] [Sub A] [SMul ℚ A] (t : A) : A :=
  (printedCenterCoeffs 0) • evalRecurrence t 0 -
  (-printedCenterCoeffs 1) • evalRecurrence t 1 -
  (-printedCenterCoeffs 2) • evalRecurrence t 2 -
  (-printedCenterCoeffs 3) • evalRecurrence t 3 -
  (-printedCenterCoeffs 4) • evalRecurrence t 4 -
  (-printedCenterCoeffs 5) • evalRecurrence t 5

/-- The approximate inverse multiplier printed in Table 1. -/
def sourceInverse {A : Type*} [One A] [Mul A] [Add A] [Sub A] [SMul ℚ A] (t : A) : A :=
  (printedInverseCoeffs 0) • evalRecurrence t 0 +
  (printedInverseCoeffs 1) • evalRecurrence t 1 +
  (printedInverseCoeffs 2) • evalRecurrence t 2 +
  (printedInverseCoeffs 3) • evalRecurrence t 3 +
  (printedInverseCoeffs 4) • evalRecurrence t 4 +
  (printedInverseCoeffs 5) • evalRecurrence t 5

/-- The input `2 − P₁ − P₅ / 2` of the square root. -/
def sourceInput {A : Type*} [One A] [OfNat A 2] [Mul A] [Sub A] [SMul ℚ A] (t : A) : A :=
  2 - evalRecurrence t 1 - (1 / 2 : ℚ) • evalRecurrence t 5

end ChaosSquareRoot
