import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# An even solitary wave of the Kawahara equation: definitions

M. Cadiot, J.-P. Lessard, J.-C. Nave, *Rigorous computation of solutions of semi-linear PDEs on
unbounded domains via spectral methods*, arXiv:2302.12877v3: equation (75) and its coefficients,
page 31; `T`, `c` and Theorem 6.6, page 35; Theorem 6.8, Table 1 and Remark 6.9, page 37.

At `T = 0.35`, `c = 0.9` the equation is `u - (1/12) u'' + (239/2880) u'''' + (15/2) u^2 = 0`. The
functions are real and of class `C^4` on the whole line. The centre and the half-width of the
interval for the eigenvalue and the evenness of the eigenfunction are chosen by this example.

The theorem `kawahara_even_soliton`, in `Analytic`, says: there is an even solution `u ≠ 0` that
tends to 0 at both ends with its derivatives through order 3; every element of the kernel of the
linearization `DF u` that is of class `C^4` and tends to 0 at both ends with its derivatives through
order 3 is a real multiple of `u'`; and `DF u` has a real eigenvalue within `nuTol` of `nuCentre`,
with an even eigenfunction that is not 0 and tends to 0 at both ends. This file has the definitions
of the statement only.
-/

noncomputable section

open Filter Topology

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

/-- The Bond number `T` (page 35). -/
def T : ℚ := 0.35

/-- The wave speed `c` (page 35). -/
def c : ℚ := 0.9

/-- The number `a(T)` (page 31); its value is `-1/120`. -/
def aT : ℚ := 1 / 6 * (1 - 3 * T)

/-- The number `b(T)` (page 31); its value is `239/28800`. -/
def bT : ℚ := 1 / 360 * (19 - 30 * T - 45 * T ^ 2)

/-- The coefficient `lambda_1` (page 31); its value is `1/12`. -/
def lam1 : ℚ := -aT / (1 - c)

/-- The coefficient `lambda_2` (page 31); its value is `239/2880`. -/
def lam2 : ℚ := bT / (1 - c)

/-- The coefficient `lambda_3` (page 31); its value is `15/2`. -/
def lam3 : ℚ := 3 / (4 * (1 - c))

/-- The centre of the interval for the eigenvalue. A choice of the example, near the first
eigenvalue of Table 1, page 37. -/
def nuCentre : ℚ := -1.145218

/-- The half-width of that interval, a choice of the example. -/
def nuTol : ℚ := 1 / 1000

/-- The linear part `L f = f - lambda_1 f'' + lambda_2 f''''` of (75), page 31. -/
def L (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (lam1 : ℝ) * iteratedDeriv 2 f x + (lam2 : ℝ) * iteratedDeriv 4 f x

/-- The linearization `L f + 2 lambda_3 u f` of (75) at `u` (Remark 6.9, page 37). -/
def DF (u f : ℝ → ℝ) (x : ℝ) : ℝ := L f x + 2 * (lam3 : ℝ) * u x * f x

/-- `f` tends to 0 as `x → +∞` and as `x → -∞`. -/
def TendsToZero (f : ℝ → ℝ) : Prop := Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0)

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
