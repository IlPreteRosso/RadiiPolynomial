import Paper

namespace WincklerLorenz

/-- There are a scale `lam` and two absolutely summable sequences that satisfy the two functional
identities of the operator of page 10 at the real points of the two intervals, with every evaluation
in its closed disk, `0 < lam < 1`, and distance at most `1/10000` from the twenty decimals. -/
theorem lorenz_renormalization_identities : ∃ (lam : ℝ) (a b : ℕ → ℝ),
    Summable (fun k => |a k|) ∧ Summable (fun k => |b k|) ∧
    IsScale lam a ∧ FixedLeft lam a b ∧ FixedRight lam a b ∧
    0 < lam ∧ lam < 1 ∧
    (∑' k : ℕ, |a k - (a0 k : ℝ)|) + (∑' k : ℕ, |b k - (b0 k : ℝ)|) ≤ (err : ℝ) := by
  sorry

end WincklerLorenz
