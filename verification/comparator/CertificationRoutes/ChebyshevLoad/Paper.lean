import Mathlib

/-!
# Signed load on a strip

This synthetic problem uses ordinary length on [-1,1] and the undoubled series
∑ aₙ Tₙ(x), where Tₙ(cos θ) = cos(nθ). All admissible tails are allowed.
-/

noncomputable section

namespace ChebyshevLoadCheck

/-- The five given coefficients and the unweighted ℓ¹ budget from index five onward. -/
def Admissible (a : ℕ → ℝ) : Prop :=
  a 0 = 1 / 2 ∧ a 1 = -1 / 4 ∧ a 2 = 3 / 4 ∧ a 3 = 1 / 8 ∧ a 4 = -1 / 2 ∧
  ∃ m : ℝ, HasSum (fun n : ℕ => |a (n + 5)|) m ∧ m ≤ 1 / 1000

/-- Every entry multiplies exactly one copy of the first-kind polynomial. -/
def loadDensity (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x

/-- Ordinary signed load with respect to length on the strip. -/
def load (a : ℕ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, loadDensity a x

/-- A separate hypothesis on the same head. The powers use the absolute indices. -/
def WeightedAdmissible (a : ℕ → ℝ) : Prop :=
  a 0 = 1 / 2 ∧ a 1 = -1 / 4 ∧ a 2 = 3 / 4 ∧ a 3 = 1 / 8 ∧ a 4 = -1 / 2 ∧
  ∃ m : ℝ, HasSum (fun n : ℕ => |a (n + 5)| * (2 : ℝ)^(n + 5)) m ∧ m ≤ 1 / 1000

end ChebyshevLoadCheck
