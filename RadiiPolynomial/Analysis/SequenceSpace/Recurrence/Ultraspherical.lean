import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The normalized ultraspherical recurrence

Normalize at t = 1. In this convention d = 0, 1 and 2 correspond to the
first-kind Chebyshev, Legendre and normalized second-kind families.
See DLMF §18.9(i), Table 18.9.1, and §18.14.4 for the endpoint values.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open Filter Topology

/-- The backward coefficient at order d ≥ 0 (twice the Gegenbauer parameter).
At zero the value is zero even for d = 0, by the convention for real division. -/
def ultraspherical (d : ℝ) (n : ℕ) : ℝ := n / (2*(n : ℝ)+d)

theorem ultraspherical_zero (d : ℝ) : ultraspherical d 0 = 0 := by simp [ultraspherical]

theorem ultraspherical_monotone {d : ℝ} (hd : 0 ≤ d) : Monotone (ultraspherical d) := by
  intro i j h
  by_cases hi : i = 0
  · rw [hi, ultraspherical_zero]
    unfold ultraspherical
    positivity
  have hi' : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hij : (i:ℝ) ≤ j := by exact_mod_cast h
  have hj := hi'.trans_le hij
  unfold ultraspherical
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hij hd]

theorem ultraspherical_le_half {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : ultraspherical d n ≤ 1/2 := by
  by_cases hn : n = 0
  · rw [hn, ultraspherical_zero]; norm_num
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ)+d)).mpr (by linarith)

theorem tendsto_ultraspherical (d : ℝ) : Tendsto (ultraspherical d) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => d / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => 1 / (2 + d / (n : ℝ))) atTop (𝓝 (1/(2+0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add ht) (by norm_num)
  rw [add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold ultraspherical
  rw [← mul_div_mul_right _ (2 + d/(n : ℝ)) hn', one_mul, add_mul, div_mul_cancel₀ _ hn']

end RadiiPolynomial.Recurrence
