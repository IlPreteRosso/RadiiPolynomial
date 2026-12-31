import Paper
import RadiiPolynomial.Examples.CertificationRoutes.UltrasphericalRoot

namespace UltrasphericalRootCheck

/-- One expansion of the correction works on the entire closed interval. -/
theorem positive_branch :
    ∃ u : ℕ → ℝ, (∃ m : ℝ, HasSum (fun n => |u n| * (2 : ℝ)^n) m ∧ m ≤ 3/5) ∧
      ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n => u n * mode t n)
        (Real.sqrt (1 + (4 * t^2 - 1)/16) - 1) := by
  have eq (t : ℝ) (n : ℕ) : mode t n =
      RadiiPolynomial.Recurrence.mode (RadiiPolynomial.Recurrence.ultraspherical 2) t n := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih ih' =>
      rw [mode, RadiiPolynomial.Recurrence.mode, ih, ih']
      rfl
  simp only [eq]
  exact RadiiPolynomial.Examples.CertificationRoutes.UltrasphericalRoot.positive_branch

/-- No power series for the same branch has finite absolute mass at this weight. -/
theorem no_taylor_branch :
    ¬ ∃ a : ℕ → ℝ, Summable (fun n => |a n| * (2 : ℝ)^n) ∧
      ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n => a n * t^n)
        (Real.sqrt (1 + (4 * t^2 - 1)/16)) :=
  RadiiPolynomial.Examples.CertificationRoutes.no_taylor_branch

end UltrasphericalRootCheck
