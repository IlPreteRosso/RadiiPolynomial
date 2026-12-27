import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Numbers

/-!
# A renormalization operator for Lorenz maps: the statement

Björn Winckler, *A renormalization fixed point for Lorenz maps*, arXiv:0908.0723v2 (14 March 2010).
The operator is on page 10 (Section 5.1), the coordinates and the norm on page 10 (Section 5.2,
Definitions 5.1 and 5.2), and the critical exponent 2 on page 5.

A pair of real sequences `a`, `b` gives the two branches `f a` and `g b`. The predicates state the
scale and the two components of the fixed point equation of the printed operator, multiplied by the
scale `lam`, at the real points of the two printed intervals. Each evaluation carries the condition
that its point lies in the closed disk of the series.
-/

noncomputable section

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

/-- The function `phi` with coefficients `a` (page 10), at a real point. -/
def phi (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, a k * ((z - 1) / (s : ℝ)) ^ k

/-- The function `psi` with coefficients `b` (page 10), at a real point. -/
def psi (b : ℕ → ℝ) (z : ℝ) : ℝ := -1 + z * ∑' k : ℕ, b k * (z / (t : ℝ)) ^ k

/-- The branch `f(x) = phi(x^2)` (page 10); the exponent 2 is printed on page 5. -/
def f (a : ℕ → ℝ) (x : ℝ) : ℝ := phi a (x ^ 2)

/-- The branch `g(x) = psi(x^2)` (page 10); the exponent 2 is printed on page 5. -/
def g (b : ℕ → ℝ) (x : ℝ) : ℝ := psi b (x ^ 2)

/-- `f` may be evaluated at `x`: the point `x^2` is in the closed disk of `phi` (page 10). -/
def InDomF (x : ℝ) : Prop := |x ^ 2 - 1| ≤ (s : ℝ)

/-- `g` may be evaluated at `x`: the point `x^2` is in the closed disk of `psi` (page 10). -/
def InDomG (x : ℝ) : Prop := |x ^ 2| ≤ (t : ℝ)

/-- `lam = -f(f(-1))` (page 10), with both evaluations of `f` defined. -/
def IsScale (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  InDomF (-1) ∧ InDomF (f a (-1)) ∧ lam = -f a (f a (-1))

/-- The first component of the fixed point equation (page 10) on the interval [-1, 0] (page 9), with
every evaluation of `f` and `g` defined. -/
def FixedLeft (lam : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 0,
    InDomF x ∧ InDomF (lam * x) ∧ InDomG (f a (lam * x)) ∧
      lam * f a x = g b (f a (lam * x))

/-- The second component of the fixed point equation (page 10) on the interval [0, r] with
`r = f(0)` (page 9), with every evaluation of `f` and `g` defined. -/
def FixedRight (lam : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) (f a 0),
    InDomG x ∧ InDomG (lam * x) ∧ InDomF (g b (lam * x)) ∧ InDomF (f a (g b (lam * x))) ∧
      lam * g b x = f a (f a (g b (lam * x)))

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
