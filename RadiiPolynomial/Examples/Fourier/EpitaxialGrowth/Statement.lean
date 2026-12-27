import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Epitaxial growth on the torus: the statement

David M. Ambrose, *The radius of analyticity for solutions to a problem in epitaxial growth on the
torus*, arXiv:1807.01740v1 (4 July 2018).
The equation is `h_t = Laplace (exp (-Laplace h))` with `h(0, .) = h_0` ((1) and (2), page 1). The
mean zero of the data and the norm (7) are on page 3, Theorem 1 is on page 8.

The definitions state the equation for the Fourier coefficients `h_k(t)`, `k ∈ ℤ²`: the `k`-th
coefficient of `-Laplace h` is `|k|² h_k`, and the `k`-th coefficient of `Laplace g` is `-|k|²`
times that of `g`. The dimension 2, the period `2 pi` in each variable and the Euclidean norm of `k`
are chosen by this example: the paper has every dimension and does not state the other two.
-/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

/-- The Euclidean norm of `k` in Z^2 (dimension and norm chosen by this example). -/
def absK (k : ℤ × ℤ) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- The bound on the data (Theorem 1, page 8). -/
def dataBound (α : ℝ) : ℝ := (1 - α) / (2 * (2 - α))

/-- The family `h0` has mean zero (page 3), and the sum of `|k|^2 |h0_k|` converges and is at most
the bound of Theorem 1, page 8. -/
def IsData (α : ℝ) (h0 : ℤ × ℤ → ℂ) : Prop :=
  h0 0 = 0 ∧ Summable (fun k : ℤ × ℤ => absK k ^ 2 * ‖h0 k‖) ∧
    ∑' k : ℤ × ℤ, absK k ^ 2 * ‖h0 k‖ ≤ dataBound α

/-- The values `exp (alpha t |k|) |h_k(t)|` for `t` in [0, infinity) ((7), page 3). -/
def weightedValues (α : ℝ) (h : ℤ × ℤ → ℝ → ℂ) (k : ℤ × ℤ) : Set ℝ :=
  (fun t : ℝ => Real.exp (α * t * absK k) * ‖h k t‖) '' Set.Ici 0

/-- The norm (7), page 3, with exponent 2 (Theorem 1, page 8) is finite: for `k ≠ 0` the values are
bounded, and the sum of `|k|^2` times their suprema converges. -/
def HasFiniteNorm (α : ℝ) (h : ℤ × ℤ → ℝ → ℂ) : Prop :=
  (∀ k : ℤ × ℤ, k ≠ 0 → BddAbove (weightedValues α h k)) ∧
    Summable (fun k : ℤ × ℤ => absK k ^ 2 * sSup (weightedValues α h k))

/-- The function `exp (i k.x)`, with period 2 pi in each variable (chosen by this example). -/
def wave (k : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

/-- The function `exp (-Laplace h)` of (1), page 1, at time `t`, for the function with Fourier
coefficients `h_j(t)`. -/
def expNegLaplace (h : ℤ × ℤ → ℝ → ℂ) (t : ℝ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (∑' j : ℤ × ℤ, ((absK j ^ 2 : ℝ) : ℂ) * h j t * wave j x)

/-- The `k`-th Fourier coefficient of a function on [0, 2 pi]^2. -/
def fourierCoef (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ x in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi), f x * wave (-k) x

/-- `h` solves (1) with the initial condition (2), page 1, in Fourier coefficients: each coefficient
is continuous on [0, infinity), has the value `h0_k` at 0, and satisfies the equation at every
`t > 0`. -/
def IsSolution (h0 : ℤ × ℤ → ℂ) (h : ℤ × ℤ → ℝ → ℂ) : Prop :=
  (∀ k : ℤ × ℤ, ContinuousOn (h k) (Set.Ici 0) ∧ h k 0 = h0 k) ∧
    ∀ t : ℝ, 0 < t → ∀ k : ℤ × ℤ,
      HasDerivAt (h k) (-((absK k ^ 2 : ℝ) : ℂ) * fourierCoef (expNegLaplace h t) k) t

end RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

end
