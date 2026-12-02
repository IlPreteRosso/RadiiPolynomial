import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Breden's Table 1 and the Legendre coefficient space

The data are from Proposition 2.16, Table 1, and Remark 2.17 of
[A posteriori validation of generalized polynomial chaos expansions](https://arxiv.org/abs/2203.02404).
The decimal coefficients are exact. The polynomials are the Legendre polynomials normalized
by `Pₙ(1) = 1`.
-/

noncomputable section

namespace BredenTable1

def P₂ (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2
def P₃ (t : ℝ) : ℝ := (5 * t ^ 3 - 3 * t) / 2
def P₄ (t : ℝ) : ℝ := (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8
def P₅ (t : ℝ) : ℝ := (63 * t ^ 5 - 70 * t ^ 3 + 15 * t) / 8

/-- The input polynomial in Proposition 2.16. -/
def input (t : ℝ) : ℝ := 2 - t - P₅ t / 2

/-- The center polynomial using the six signed coefficients printed in Table 1. -/
def center (t : ℝ) : ℝ :=
  1.397466142483791 - 0.361966926543100 * t - 0.034437671606020 * P₂ t -
    0.010225992059514 * P₃ t - 0.025424456095587 * P₄ t - 0.184395889766637 * P₅ t

/-- Expectation for the uniform probability distribution on `[-1, 1]`. -/
def uniformMean (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ t in (-1 : ℝ)..1, f t

/-- The Table 1 centre in the original Legendre basis, extended by zero. -/
def centerCoeff (n : ℕ) : ℝ :=
  if hn : n < 6 then
    (![1.397466142483791, -0.361966926543100, -0.034437671606020,
      -0.010225992059514, -0.025424456095587, -0.184395889766637] : Fin 6 → ℝ) ⟨n, hn⟩
  else 0

/-- Real coefficient sequences with finite sum of absolute values. -/
def LegendreSequence := {a : ℕ → ℝ // Summable (fun n => |a n|)}

/-- The normalized Legendre polynomial of every degree, in the original variable. -/
def legendreAtom (n : ℕ) (t : ℝ) : ℝ :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - t) / 2)

/-- Sum the series in the original Legendre basis. -/
def legendreSeries (a : LegendreSequence) (t : ℝ) : ℝ :=
  ∑' n, a.val n * legendreAtom n t

end BredenTable1
