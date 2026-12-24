import Mathlib

/-!
# The approximation of the Blasius solution on `[0, 5/2]`

O. Costin and S. Tanveer, *Analytical approximation of Blasius' similarity solution with rigorous
error bounds*, arXiv:1303.1416v1: the initial value problem (4), (5) and the polynomial (7), page 2;
the coefficients (8), the approximation (11) and the bounds (14), page 3; Proposition 2, page 4. The
printed fractions and decimals are exact.

Only the interval `[0, 5/2]` is treated. Theorem 1 of the paper on the half line is out of scope.
-/

noncomputable section

namespace CostinTanveerBlasius

/-- The right end of the interval ((11) and (14), page 3). -/
def xEnd : ℚ := 5 / 2

/-- The interval `[0, 5/2]` ((11) and (14), page 3). -/
def I : Set ℝ := Set.Icc 0 (xEnd : ℝ)

/-- The numbers `p_0, ..., p_12` ((8), page 3). -/
def p : Fin 13 → ℚ :=
  ![-510 / 10445149, -18523 / 5934, -42998 / 441819, 113448 / 81151, -65173 / 22093,
    390101 / 6016, -2326169 / 9858, 4134879 / 7249, -1928001 / 1960, 20880183 / 19117,
    -1572554 / 2161, 1546782 / 5833, -1315241 / 32239]

/-- The polynomial `P` ((7), page 2). -/
def P (y : ℝ) : ℝ :=
  ∑ j : Fin 13,
    2 / (5 * (((j : ℕ) : ℝ) + 2) * (((j : ℕ) : ℝ) + 3) * (((j : ℕ) : ℝ) + 4)) *
      ((p j : ℚ) : ℝ) * y ^ (j : ℕ)

/-- The approximation `F0`: the formula of (11), page 3, for `x` in `[0, 5/2]`. -/
def F0 (x : ℝ) : ℝ := x ^ 2 / 2 + x ^ 4 * P (2 / 5 * x)

/-- The bound for `F - F0` ((14), page 3). -/
def errF : ℚ := 4e-6

/-- The bound for `F' - F0'` ((14), page 3). -/
def errDF : ℚ := 4.5e-6

/-- The bound for `F'' - F0''` ((14), page 3). -/
def errDDF : ℚ := 3.5e-6

/-- `F` solves (4) and (5), page 2, on `[0, 5/2]`, and `dF`, `ddF`, `dddF` are its first three
derivatives there. At the two ends of the interval the derivatives are one-sided. -/
def IsBlasiusSolution (F dF ddF dddF : ℝ → ℝ) : Prop :=
  (∀ x ∈ I, HasDerivWithinAt F (dF x) I x ∧ HasDerivWithinAt dF (ddF x) I x ∧
    HasDerivWithinAt ddF (dddF x) I x) ∧
  (∀ x ∈ I, dddF x + F x * ddF x = 0) ∧
  F 0 = 0 ∧ dF 0 = 0 ∧ ddF 0 = 1

end CostinTanveerBlasius
