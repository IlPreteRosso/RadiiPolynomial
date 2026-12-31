import Mathlib

/-!
# Normalized ultraspherical modes for the perturbed square equation

The real parameter d is twice the Gegenbauer parameter. At d = 0 the
recurrence gives the first-kind Chebyshev polynomials.
-/

noncomputable section

namespace RecurrenceSquareCheck

/-- The backward coefficient in the multiplication-by-t recurrence.
At index zero Lean's division convention gives zero, including for d = 0. -/
def ultra (d : ℝ) (n : ℕ) : ℝ := n / (2*(n:ℝ)+d)

/-- Constant and linear modes are 1 and t. For j ≥ 1 the recurrence reads
t Pⱼ = (1 - cⱼ) Pⱼ₊₁ + cⱼ Pⱼ₋₁. Each coefficient occurs once. -/
def mode (c : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => (t * mode c t (n+1) - c (n+1) * mode c t n) / (1-c (n+1))

end RecurrenceSquareCheck
