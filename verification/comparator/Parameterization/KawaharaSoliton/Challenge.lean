import Paper

namespace CadiotLessardNaveKawahara

/-- **An even solitary wave of the Kawahara equation.** At `T = 0.35`, `c = 0.9` there is an even
nonzero `C^4` function `u` on the line which solves `L u + lam3 u^2 = 0` and tends to 0 at both ends
with its derivatives of order at most 3. Every element `w` of the kernel of the linearization,
`DF u w = 0`, that is of class `C^4` and tends to 0 at both ends with its derivatives through order
3 is a real multiple of `u'`. There are a real `nu` within `1/1000` of `-1.145218` and an even
nonzero `C^4` function `v` that tends to 0 at both ends with `DF u v = nu v`.

Not proved: a distance from `u` to an approximation, uniqueness of `u` or an identification with the
wave of the reference, simplicity of `nu`, a further eigenvalue, the periodic problem, and stability
in time. -/
theorem kawahara_even_soliton : ∃ u : ℝ → ℝ,
    ContDiff ℝ 4 u ∧ Function.Even u ∧ u ≠ 0 ∧
    (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k u)) ∧
    (∀ x : ℝ, L u x + (lam3 : ℝ) * u x ^ 2 = 0) ∧
    (∀ w : ℝ → ℝ, ContDiff ℝ 4 w →
      (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k w)) →
      (∀ x : ℝ, DF u w x = 0) →
      ∃ a : ℝ, ∀ x : ℝ, w x = a * deriv u x) ∧
    (∃ (nu : ℝ) (v : ℝ → ℝ), |nu - (nuCentre : ℝ)| ≤ (nuTol : ℝ) ∧
      ContDiff ℝ 4 v ∧ Function.Even v ∧ v ≠ 0 ∧ TendsToZero v ∧
      ∀ x : ℝ, DF u v x = nu * v x) := by
  sorry

end CadiotLessardNaveKawahara
