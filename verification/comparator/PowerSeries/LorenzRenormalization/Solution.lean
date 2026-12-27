import Paper
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Analytic

namespace WincklerLorenz

theorem lorenz_renormalization_identities : ∃ (lam : ℝ) (a b : ℕ → ℝ),
    Summable (fun k => |a k|) ∧ Summable (fun k => |b k|) ∧
    IsScale lam a ∧ FixedLeft lam a b ∧ FixedRight lam a b ∧
    0 < lam ∧ lam < 1 ∧
    (∑' k : ℕ, |a k - (a0 k : ℝ)|) + (∑' k : ℕ, |b k - (b0 k : ℝ)|) ≤ (err : ℝ) :=
  RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.lorenz_renormalization_identities

end WincklerLorenz
