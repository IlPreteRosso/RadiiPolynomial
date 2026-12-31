import Mathlib

/-!
# A normalized second-kind expansion

One mode occurs at each degree. The index starts at zero and the normalization
is Pₙ(1) = 1. A power series instead uses modes tⁿ.
-/

noncomputable section
namespace UltrasphericalRootCheck

/-- The backward coefficient for the normalized second-kind recurrence. -/
def back (j : ℕ) : ℝ := j / (2 * (j:ℝ) + 2)

/-- Starting with 1 and t, solve t Pⱼ = (1-cⱼ) Pⱼ₊₁ + cⱼ Pⱼ₋₁ for the next mode. -/
def mode (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => (t * mode t (n+1) - back (n+1) * mode t n) / (1 - back (n+1))

end UltrasphericalRootCheck
