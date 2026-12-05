import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

/-! # Checking exact rational Newton bounds at a radius

Equation-specific estimates produce bounds at a proposed radius. A user can
use the computed bounds, verify outward replacements, or search a finite
schedule of radii. A search result carries the actual test it passed.
-/
namespace RadiiPolynomial

/-- A displacement, the two linear error bounds, and a derivative-variation cap. -/
structure NewtonBoundsQ where
  Y₀ : ℚ
  Z₀ : ℚ
  Z₁ : ℚ
  Z₂ : ℚ
  deriving DecidableEq, Repr

namespace NewtonBoundsQ

def margin (b : NewtonBoundsQ) (r : ℚ) : ℚ :=
  b.Z₂ * r ^ 2 - (1 - b.Z₀ - b.Z₁) * r + b.Y₀

def Accepts (b : NewtonBoundsQ) (r : ℚ) : Prop := 0 < r ∧ b.margin r < 0

instance (b : NewtonBoundsQ) (r : ℚ) : Decidable (b.Accepts r) := by
  unfold Accepts; infer_instance

/-- Every computed cost is at most the corresponding outward cap. -/
def Dominates (cap cost : NewtonBoundsQ) : Prop :=
  cost.Y₀ ≤ cap.Y₀ ∧ cost.Z₀ ≤ cap.Z₀ ∧ cost.Z₁ ≤ cap.Z₁ ∧ cost.Z₂ ≤ cap.Z₂

instance (cap cost : NewtonBoundsQ) : Decidable (cap.Dominates cost) := by
  unfold Dominates; infer_instance

theorem accepts_of_dominates {cap cost : NewtonBoundsQ} {r : ℚ}
    (hc : cap.Dominates cost) (hr : cap.Accepts r) : cost.Accepts r := by
  obtain ⟨hy, hz, hm, hv⟩ := hc
  obtain ⟨hr, hs⟩ := hr
  refine ⟨hr, lt_of_le_of_lt ?_ hs⟩
  unfold margin
  have hlin : 1 - cap.Z₀ - cap.Z₁ ≤ 1 - cost.Z₀ - cost.Z₁ := by linarith
  linarith [mul_le_mul_of_nonneg_right hlin hr.le, mul_le_mul_of_nonneg_right hv (sq_nonneg r)]

end NewtonBoundsQ

/-- Search an ordered list with a family's executable acceptance condition. The
radius in a successful result is certified for this predicate, including the
family's admission conditions. Failure concerns only the supplied schedule. -/
def firstAcceptedRadius (accepts : ℚ → Prop) [DecidablePred accepts] :
    List ℚ → Option {r // accepts r}
  | [] => none
  | r :: rs => if h : accepts r then some ⟨r, h⟩ else firstAcceptedRadius accepts rs

theorem firstAcceptedRadius_none_iff (accepts : ℚ → Prop) [DecidablePred accepts]
    (rs : List ℚ) : firstAcceptedRadius accepts rs = none ↔ ∀ r ∈ rs, ¬ accepts r := by
  induction rs with
  | nil => simp [firstAcceptedRadius]
  | cons r rs ih =>
    by_cases h : accepts r <;> simp [firstAcceptedRadius, h, ih]

end RadiiPolynomial
