import Mathlib.Analysis.Calculus.Deriv.Basic
import RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Numbers

/-!
# The Blasius approximation of Costin and Tanveer: the statement

O. Costin and S. Tanveer, *Analytical approximation of Blasius' similarity solution with rigorous
error bounds*, arXiv:1303.1416v1. The example treats Proposition 2 (page 4) on `[0, 5/2]`: the
solution `F` of `F''' + F F'' = 0`, `F(0) = F'(0) = 0`, `F''(0) = 1` against the printed polynomial
`F0`, with the bounds (14) for `F`, `F'` and `F''`.

Theorem 1 of the paper on the half line is out of scope: nothing is said here about `x > 5/2`, the
constants `(a, b, c)`, the bounds (15), or the value of `f''(0)` for the boundary value problem.
-/

noncomputable section

namespace RadiiPolynomial.Examples.IVP.Chebyshev.Blasius

/-- The interval `[0, 5/2]` ((11) and (14), page 3). -/
def I : Set ℝ := Set.Icc 0 (xEnd : ℝ)

/-- The polynomial `P` ((7), page 2). -/
def P (y : ℝ) : ℝ :=
  ∑ j : Fin 13,
    2 / (5 * (((j : ℕ) : ℝ) + 2) * (((j : ℕ) : ℝ) + 3) * (((j : ℕ) : ℝ) + 4)) *
      ((p j : ℚ) : ℝ) * y ^ (j : ℕ)

/-- The approximation `F0`: the formula of (11), page 3, for `x` in `[0, 5/2]`. -/
def F0 (x : ℝ) : ℝ := x ^ 2 / 2 + x ^ 4 * P (2 / 5 * x)

/-- `F` solves (4) and (5), page 2, on `[0, 5/2]`, and `dF`, `ddF`, `dddF` are its first three
derivatives there. At the two ends of the interval the derivatives are one-sided. -/
def IsBlasiusSolution (F dF ddF dddF : ℝ → ℝ) : Prop :=
  (∀ x ∈ I, HasDerivWithinAt F (dF x) I x ∧ HasDerivWithinAt dF (ddF x) I x ∧
    HasDerivWithinAt ddF (dddF x) I x) ∧
  (∀ x ∈ I, dddF x + F x * ddF x = 0) ∧
  F 0 = 0 ∧ dF 0 = 0 ∧ ddF 0 = 1

end RadiiPolynomial.Examples.IVP.Chebyshev.Blasius
