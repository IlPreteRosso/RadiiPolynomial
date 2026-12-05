import RadiiPolynomial.Certification.Rational.NewtonBounds
import RadiiPolynomial.Core.Monomial

/-!
# `ℚ` margin tools for the radii polynomial

Kernel-decidable `ℚ` mirrors of the general radii polynomial and their casts to `ℝ`:
* `generalRadiiPolynomial_ratCast` — `generalRadiiPolynomial` with a constant `Z₂` at rational
  data is the cast of the rational value `Z₂ r² - (1 - Z₀ - Z₁) r + Y₀`;
* `generalRadiiPolynomial_neg_of_Q_const` — its negativity reduces to one rational inequality
  (one decidable check on `ℚ` discharges `generalRadiiPolynomial … r < 0` at the cast data);
* `generalRadiiPolynomial_powDivDiff_neg_of_Q` — the same reduction for the curvature
  `Z₂(r) = (e + 1) K H_e(ρ + r, ρ)` of a monomial map of degree `e + 1` (`powDivDiff` of
  `Core/Monomial.lean`), division-free.
-/

namespace RadiiPolynomial

/-- The general radii polynomial with a constant `Z₂` at rational data is the cast of a rational
value. -/
theorem generalRadiiPolynomial_ratCast (Y₀ Z₀ Z₁ Z₂ r : ℚ) :
    generalRadiiPolynomial (Y₀ : ℝ) (Z₀ : ℝ) (Z₁ : ℝ) (fun _ => (Z₂ : ℝ)) (r : ℝ) =
      ((Z₂ * r ^ 2 - (1 - Z₀ - Z₁) * r + Y₀ : ℚ) : ℝ) := by
  unfold generalRadiiPolynomial; push_cast; ring

/-- Negativity of the general radii polynomial with a constant `Z₂` at rational data reduces to
one rational inequality. -/
theorem generalRadiiPolynomial_neg_of_Q_const (Y₀ Z₀ Z₁ Z₂ q : ℚ)
    (hQ : Z₂ * q ^ 2 - (1 - Z₀ - Z₁) * q + Y₀ < 0) :
    generalRadiiPolynomial (Y₀ : ℝ) (Z₀ : ℝ) (Z₁ : ℝ) (fun _ => (Z₂ : ℝ)) (q : ℝ) < 0 := by
  rw [generalRadiiPolynomial_ratCast]
  exact_mod_cast hQ


namespace NewtonBoundsQ

theorem negative_real {b : NewtonBoundsQ} {r : ℚ} (h : b.Accepts r) :
    generalRadiiPolynomial (b.Y₀ : ℝ) (b.Z₀ : ℝ) (b.Z₁ : ℝ)
      (fun _ => (b.Z₂ : ℝ)) (r : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ h.2

end NewtonBoundsQ

/-- **The radii check of degree `e + 1`**: at rational data, negativity of the general radii
polynomial with the curvature `Z₂(r) = (e + 1) K H_e(ρ + r, ρ)` is the rational inequality
`(e + 1) K H_e(ρ + q, ρ) q² − (1 − Z₀ − Z₁) q + Y₀ < 0` (division-free, one decidable check). -/
theorem generalRadiiPolynomial_powDivDiff_neg_of_Q (e : ℕ) (Y₀ Z₀ Z₁ K ρ q : ℚ)
    (hQ : ((e + 1 : ℕ) : ℚ) * K * powDivDiff (ρ + q) ρ e * q ^ 2 - (1 - Z₀ - Z₁) * q + Y₀ < 0) :
    generalRadiiPolynomial (Y₀ : ℝ) (Z₀ : ℝ) (Z₁ : ℝ)
      (fun r => ((e + 1 : ℕ) : ℝ) * (K : ℝ) * powDivDiff ((ρ : ℝ) + r) (ρ : ℝ) e) (q : ℝ) < 0 := by
  have hc : ∀ j, ((powDivDiff (ρ + q) ρ j : ℚ) : ℝ) = powDivDiff ((ρ : ℝ) + q) (ρ : ℝ) j := by
    intro j
    induction j with
    | zero => rw [powDivDiff_zero, powDivDiff_zero, Rat.cast_zero]
    | succ j ih => rw [powDivDiff_succ, powDivDiff_succ, Rat.cast_add, Rat.cast_pow, Rat.cast_mul,
        ih, Rat.cast_add]
  rw [generalRadiiPolynomial, ← hc]
  exact_mod_cast hQ

end RadiiPolynomial
