import RadiiPolynomial.Certification.FinitePolynomial.Validate
import RadiiPolynomial.Certification.FinitePolynomial.DyadicBox
import Mathlib.Data.Fin.VecNotation

/-!
# A coupled quadratic system with an uncertain right-hand side

For every real `b₀ ∈ [−1/20, 1/20]` and `b₁ ∈ [39/20, 41/20]`, solve

```
x₀ + x₁ + (x₀−1)(x₁+1)/8                 = b₀
x₀ − x₁ + ((x₀−1)² + (x₁+1)²)/8          = b₁
```

The centre is `(1,−1)`, the sup-norm radius is `1/8`, and the return is
the inverse of the derivative at the centre. Both the exact rational description
and eight-bit outward rounding certify this same equation and localization.
Two-bit rounding loses the strict validation margin with the same choices.
-/

namespace RadiiPolynomial.Examples.FiniteDimensional.UncertainRhs

open Metric MvPolyBridge MvPolyBridge.CompPoly
open RadiiPolynomial.Certification.FinitePolynomial

private def offset₀ : CompPoly 2 := .sub (.X 0) (.C 1)
private def offset₁ : CompPoly 2 := .add (.X 1) (.C 1)

/-- The same two syntax rows are used at the rational centre, on the interval box,
and on the exact real states. -/
def polynomial : Fin 2 → CompPoly 2 := ![
  .add (.add (.X 0) (.X 1)) (.smul (1 / 8) (.mul offset₀ offset₁)),
  .add (.sub (.X 0) (.X 1)) (.smul (1 / 8) (.add (.mul offset₀ offset₀) (.mul offset₁ offset₁)))]

/-- The exact right-hand sides described by the certificate. -/
def rhs : Box 2 :=
  ![⟨-1/20, 1/20, by norm_num⟩, ⟨39/20, 41/20, by norm_num⟩]

/-- Shared validation data for exact and outward-rounded RHS descriptions. -/
def proposal : FiniteNewton 2 where
  center := ![1, -1]
  inverse := ![![1/2, 1/2], ![1/2, -1/2]]

/-- Both descriptions use the same proposal and radius. -/
def validation : Validation 2 where
  toFiniteNewton := proposal
  radius := 1 / 8
  radius_pos := by norm_num

theorem checked_exact : validation.Checks polynomial rhs := by decide +kernel

theorem checked_eight_bits : validation.Checks polynomial (rhs.roundOut 8) := by decide +kernel

theorem rejected_two_bits : ¬ validation.Checks polynomial (rhs.roundOut 2) := by decide +kernel

/-- Exact rational bounds computed from the raw syntax and signed interval operations. -/
theorem exact_bounds :
    validation.Y polynomial rhs = 1/20 ∧ validation.Z polynomial = 3/64 := by decide +kernel

/-- The coarse right-hand-side description loses inwardness, while leaving the
contraction bound unchanged. -/
theorem rounded_bounds :
    validation.Y polynomial (rhs.roundOut 8) = 13/256 ∧
      validation.Y polynomial (rhs.roundOut 2) = 1/4 := by decide +kernel

/-- The physical equation stated directly in real coordinates. -/
def Solves (b x : Fin 2 → ℝ) : Prop :=
  x 0 + x 1 + (x 0 - 1) * (x 1 + 1) / 8 = b 0 ∧
    x 0 - x 1 + ((x 0 - 1) ^ 2 + (x 1 + 1) ^ 2) / 8 = b 1

theorem solves_iff (b x : Fin 2 → ℝ) :
    Solves b x ↔ ∀ i, (polynomial i).evalBanach x = b i := by
  have h0 : (polynomial 0).evalBanach x =
      x 0 + x 1 + (x 0 - 1) * (x 1 + 1) / 8 := by
    simp [polynomial, offset₀, offset₁, CompPoly.evalBanach, smul_eq_mul]
    ring
  have h1 : (polynomial 1).evalBanach x =
      x 0 - x 1 + ((x 0 - 1) ^ 2 + (x 1 + 1) ^ 2) / 8 := by
    simp [polynomial, offset₀, offset₁, CompPoly.evalBanach, smul_eq_mul]
    ring
  rw [Fin.forall_fin_two, h0, h1]
  rfl

private theorem physical_of_check {description : Box 2} {b : Fin 2 → ℝ}
    (h : validation.Checks polynomial description) (hb : description.Contains b) :
    ∃ x ∈ ball (![1, -1] : Fin 2 → ℝ) (1/8), Solves b x ∧
      ∀ y ∈ closedBall (![1, -1] : Fin 2 → ℝ) (1/8), Solves b y → y = x := by
  have hc : validation.centerR = (![1, -1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> norm_num [Validation.centerR, validation, proposal]
  have hr : (validation.radius : ℝ) = 1/8 := by norm_num [validation]
  simpa only [solves_iff, ← hc, ← hr] using validation.exists_solution polynomial h hb

/-- Exact rational description: each admissible real RHS has one
solution in the open ball, unique among solutions in the closed ball. -/
theorem uniform_root (b : Fin 2 → ℝ)
    (hb₀ : -(1/20 : ℝ) ≤ b 0 ∧ b 0 ≤ 1/20)
    (hb₁ : (39/20 : ℝ) ≤ b 1 ∧ b 1 ≤ 41/20) :
    ∃ x ∈ ball (![1, -1] : Fin 2 → ℝ) (1/8), Solves b x ∧
      ∀ y ∈ closedBall (![1, -1] : Fin 2 → ℝ) (1/8), Solves b y → y = x := by
  apply physical_of_check checked_exact
  intro i
  fin_cases i
  · simpa [rhs, LeanCert.Core.IntervalRat.mem_def, neg_div] using hb₀
  · simpa [rhs, LeanCert.Core.IntervalRat.mem_def] using hb₁

/-- Eight-bit description checks the same exact inputs and returns the same
problem and localization. -/
theorem uniform_root_eight_bits (b : Fin 2 → ℝ) (hb : rhs.Contains b) :
    ∃ x ∈ ball (![1, -1] : Fin 2 → ℝ) (1/8), Solves b x ∧
      ∀ y ∈ closedBall (![1, -1] : Fin 2 → ℝ) (1/8), Solves b y → y = x :=
  physical_of_check checked_eight_bits (hb.roundOut 8)

end RadiiPolynomial.Examples.FiniteDimensional.UncertainRhs
