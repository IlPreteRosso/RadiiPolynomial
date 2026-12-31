import Paper

namespace RecurrenceSquareCheck

/-- A single small correction series solves the square equation on the whole interval
and selects the branch that changes sign at zero. -/
theorem interval_branch {d : ℝ} (hd : 0 ≤ d) :
    ∃ (a : ℝ) (u : ℕ → ℝ), a = 0 ∧
      (∃ m : ℝ, HasSum (fun n : ℕ => |u n| * (2 : ℝ)^n) m ∧ m ≤ 1/100) ∧
      ∀ t : ℝ, |t| ≤ 1 → ∃ z : ℝ,
        HasSum (fun n : ℕ => u n * mode (ultra d) t n) z ∧
        (t + z)^2 + a = t^2 + (1/1000 : ℝ)*t^3 ∧
        t + z = t * Real.sqrt (1 + t/1000) := by
  sorry

end RecurrenceSquareCheck
