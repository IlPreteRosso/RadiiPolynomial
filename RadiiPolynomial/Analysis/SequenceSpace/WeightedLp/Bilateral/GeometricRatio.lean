import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Bilateral.MultilinearConvolution
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Scalar

/-!
# The fibre sums of the geometric weight at degrees two and three

For the geometric weight `m k = ν ^ |k|` with `1 < ν`, put `r = ν⁻⁴` and `N = |n|`. The two-factor
squared ratio `(m n / (m j * m (n − j))) ^ 2` is `1` for `j` between `0` and `n` and `r ^ s` at
distance `s` outside. The ratio recursion of `MultilinearConvolution` (`hasSum_fibreRatioSq_succ`,
from `S_1 ≡ 1`) and the geometric series give the closed forms

* `S_2(n) = N + 1 + 2 r / (1 − r)` (`hasSum_fibreRatioSq_geom_two`, `geomFibreSum₂`);
* `S_3(n) = (N + 1)(N + 2)/2 + 3 N r / (1 − r) + 6 r / (1 − r) ^ 2`
  (`hasSum_fibreRatioSq_geom_three`, `geomFibreSum₃`).

Since `q(N) / N²` decreases for `q = geomFibreSum₃ ν`, a multiplier with `‖τ n‖ ≤ 1 / (κ |n|)` off
the head `|n| ≤ N₀` satisfies `‖τ n‖ * √S_3(n) ≤ √(q(N₀ + 1)) / (κ (N₀ + 1))` there
(`norm_mul_sqrt_tsum_fibreRatioSq_geom_three_le`): the tail bound that the smoothed cubic
convolution `multiConvCMM` consumes off the head.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.WeightedLp.Bilateral

section Geometric

/-- The closed form of `S_2` at the geometric weight `ν ^ |·|`: with `r = ν⁻⁴`,
`N + 1 + 2 r / (1 − r)`. -/
def geomFibreSum₂ (ν N : ℝ) : ℝ :=
  N + 1 + 2 * (ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹)

/-- The closed form of `S_3` at the geometric weight `ν ^ |·|`: with `r = ν⁻⁴`,
`(N + 1)(N + 2)/2 + 3 N r / (1 − r) + 6 r / (1 − r) ^ 2`. -/
def geomFibreSum₃ (ν N : ℝ) : ℝ :=
  (N + 1) * (N + 2) / 2 + 3 * N * (ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) +
    6 * (ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) ^ 2

/-- The two-factor squared ratio of `ν ^ |·|` is a power of `ν⁻⁴`. -/
private theorem geom_ratio_sq_eq {ν : ℝ} (hν : ν ≠ 0) {N A B t : ℕ} (h : A + B = N + 2 * t) :
    (ν ^ N / (ν ^ A * ν ^ B)) ^ 2 = ((ν ^ 4)⁻¹) ^ t := by
  rw [← pow_add, h, pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hν), inv_pow, inv_pow, ← pow_mul,
    ← pow_mul, show 2 * t * 2 = 4 * t by ring]

/-- `∑_{i < K} (a + b (c − i)) = K a + b (K c − K (K − 1) / 2)`. -/
private theorem sum_range_affine (a b c : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (a + b * (c - i)) = K * a + b * (K * c - K * (K - 1) / 2) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    push_cast
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The two-factor squared ratio of `ν ^ |·|` times an affine function of `|n − j|`. -/
private def geomPair (ν a b : ℝ) (n j : ℤ) : ℝ :=
  (ν ^ n.natAbs / (ν ^ j.natAbs * ν ^ (n - j).natAbs)) ^ 2 * (a + b * (n - j).natAbs)

/-- The sum of `geomPair` at `n = N ≥ 0`. -/
private theorem hasSum_geomPair_natCast {ν : ℝ} (hν : 1 < ν) (a b : ℝ) (N : ℕ) :
    HasSum (geomPair ν a b N)
      ((N + 1) * a + b * (N * (N + 1) / 2) + (2 * a + b * N) * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹)) +
        2 * b * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) ^ 2)) := by
  have hν0 : ν ≠ 0 := (zero_lt_one.trans hν).ne'
  have hr0 : 0 ≤ (ν ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_lt_one.trans hν).le 4)
  have hr1 : (ν ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hν (by norm_num))
  set r := (ν ^ 4)⁻¹
  have hG : HasSum (fun s : ℕ => r ^ (s + 1)) (r / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    simpa only [← pow_succ', div_eq_mul_inv] using h
  have hD : HasSum (fun s : ℕ => ((s : ℝ) + 1) * r ^ (s + 1)) (r / (1 - r) ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_coe_mul_geometric_of_norm_lt_one
      (r := r) (by rwa [Real.norm_of_nonneg hr0]))
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add,
      Nat.cast_one] using h
  have hT (c : ℝ) : HasSum (fun s : ℕ => r ^ (s + 1) * (c + b * ((s : ℝ) + 1)))
      (c * (r / (1 - r)) + b * (r / (1 - r) ^ 2)) :=
    ((hG.mul_left c).add (hD.mul_left b)).congr_fun fun s => by ring
  have hfin : ∑ i ∈ Finset.range (N + 1), geomPair ν a b N i =
      (N + 1) * a + b * (N * (N + 1) / 2) := by
    trans ∑ i ∈ Finset.range (N + 1), (a + b * ((N : ℝ) - i))
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 : ((N : ℤ) - i).natAbs = N - i := by omega
      rw [geomPair, Int.natAbs_natCast, Int.natAbs_natCast, h1,
        geom_ratio_sq_eq hν0 (t := 0) (by omega), pow_zero, one_mul, Nat.cast_sub hiN]
    · rw [sum_range_affine]
      push_cast
      ring
  have hnat : HasSum (fun i : ℕ => geomPair ν a b N i)
      (a * (r / (1 - r)) + b * (r / (1 - r) ^ 2) + ((N + 1) * a + b * (N * (N + 1) / 2))) := by
    refine (hasSum_nat_add_iff' (N + 1)).1 ?_
    rw [hfin, add_sub_cancel_right]
    refine (hT a).congr_fun fun s => ?_
    have h1 : ((s + (N + 1) : ℕ) : ℤ).natAbs = s + (N + 1) := Int.natAbs_natCast _
    have h2 : ((N : ℤ) - ((s + (N + 1) : ℕ) : ℤ)).natAbs = s + 1 := by omega
    rw [geomPair, Int.natAbs_natCast, h1, h2, geom_ratio_sq_eq hν0 (t := s + 1) (by omega)]
    push_cast
    ring
  have hneg : HasSum (fun s : ℕ => geomPair ν a b N (-((s : ℤ) + 1)))
      ((a + b * N) * (r / (1 - r)) + b * (r / (1 - r) ^ 2)) := by
    refine (hT (a + b * N)).congr_fun fun s => ?_
    have h1 : (-((s : ℤ) + 1)).natAbs = s + 1 := by omega
    have h2 : ((N : ℤ) - -((s : ℤ) + 1)).natAbs = N + s + 1 := by omega
    rw [geomPair, Int.natAbs_natCast, h1, h2, geom_ratio_sq_eq hν0 (t := s + 1) (by omega)]
    push_cast
    ring
  convert hnat.of_nat_of_neg_add_one hneg using 1
  ring

/-- The sum of `geomPair` at every `n`. -/
private theorem hasSum_geomPair {ν : ℝ} (hν : 1 < ν) (a b : ℝ) (n : ℤ) :
    HasSum (geomPair ν a b n)
      ((n.natAbs + 1) * a + b * (n.natAbs * (n.natAbs + 1) / 2) +
        (2 * a + b * n.natAbs) * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹)) +
        2 * b * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) ^ 2)) := by
  obtain ⟨N, rfl | rfl⟩ : ∃ N : ℕ, n = N ∨ n = -N := ⟨n.natAbs, Int.natAbs_eq n⟩
  · rw [Int.natAbs_natCast]
    exact hasSum_geomPair_natCast hν a b N
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← (Equiv.neg ℤ).hasSum_iff]
    refine (hasSum_geomPair_natCast hν a b N).congr_fun fun j => ?_
    have h1 : (-(N : ℤ) - -j).natAbs = ((N : ℤ) - j).natAbs := by omega
    simp only [Function.comp_apply, Equiv.neg_apply, geomPair, Int.natAbs_neg, h1]

variable {ν : PosReal}

/-- **The fibre sum `S_2` at the geometric weight** (`1 < ν`, `r = ν⁻⁴`): the squared ratio of
`k ↦ ν ^ |k|` is summable on the fibre of `n` in `Fin 2 → ℤ`, with sum
`|n| + 1 + 2 r / (1 − r)`. -/
theorem hasSum_fibreRatioSq_geom_two (hν : 1 < (ν : ℝ)) (n : ℤ) :
    HasSum (fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 2 n) (geomFibreSum₂ ν n.natAbs) := by
  have hP : HasSum (fun j : ℤ => ((ν : ℝ) ^ n.natAbs / ((ν : ℝ) ^ j.natAbs *
      (ν : ℝ) ^ (n - j).natAbs)) ^ 2 *
      ∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 1 (n - j) k)
      (geomFibreSum₂ ν n.natAbs) := by
    convert (hasSum_geomPair hν 1 0 n).congr_fun (g := fun j : ℤ => ((ν : ℝ) ^ n.natAbs /
      ((ν : ℝ) ^ j.natAbs * (ν : ℝ) ^ (n - j).natAbs)) ^ 2 *
      ∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 1 (n - j) k) (fun j => by
        rw [(hasSum_fibreRatioSq_one (n - j)).tsum_eq, geomPair]
        ring) using 1
    rw [geomFibreSum₂]
    ring
  have h := hasSum_fibreRatioSq_succ (m := fun k : ℤ => (ν : ℝ) ^ k.natAbs) (d := 1)
    (fun j => (hasSum_fibreRatioSq_one (n - j)).summable) hP.summable
  rw [hP.tsum_eq] at h
  exact h

/-- **The fibre sum `S_3` at the geometric weight** (`1 < ν`, `r = ν⁻⁴`): the squared ratio of
`k ↦ ν ^ |k|` is summable on the fibre of `n` in `Fin 3 → ℤ`, with sum
`(|n| + 1)(|n| + 2)/2 + 3 |n| r / (1 − r) + 6 r / (1 − r) ^ 2`. -/
theorem hasSum_fibreRatioSq_geom_three (hν : 1 < (ν : ℝ)) (n : ℤ) :
    HasSum (fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 3 n) (geomFibreSum₃ ν n.natAbs) := by
  have hr1 : (1 : ℝ) - ((ν : ℝ) ^ 4)⁻¹ ≠ 0 :=
    (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hν (by norm_num)))).ne'
  have hP : HasSum (fun j : ℤ => ((ν : ℝ) ^ n.natAbs / ((ν : ℝ) ^ j.natAbs *
      (ν : ℝ) ^ (n - j).natAbs)) ^ 2 *
      ∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 2 (n - j) k)
      (geomFibreSum₃ ν n.natAbs) := by
    convert (hasSum_geomPair hν (1 + 2 * ((ν : ℝ) ^ 4)⁻¹ / (1 - ((ν : ℝ) ^ 4)⁻¹)) 1 n).congr_fun
      (g := fun j : ℤ => ((ν : ℝ) ^ n.natAbs / ((ν : ℝ) ^ j.natAbs *
        (ν : ℝ) ^ (n - j).natAbs)) ^ 2 *
        ∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 2 (n - j) k) (fun j => by
        rw [(hasSum_fibreRatioSq_geom_two hν (n - j)).tsum_eq, geomFibreSum₂, geomPair]
        ring) using 1
    rw [geomFibreSum₃]
    generalize ((ν : ℝ) ^ 4)⁻¹ = r at hr1 ⊢
    field_simp
    ring
  have h := hasSum_fibreRatioSq_succ (m := fun k : ℤ => (ν : ℝ) ^ k.natAbs) (d := 2)
    (fun j => (hasSum_fibreRatioSq_geom_two hν (n - j)).summable) hP.summable
  rw [hP.tsum_eq] at h
  exact h

/-- `q(N) / N²` decreases: `q(N) M² ≤ q(M) N²` for `0 < M ≤ N`, `q = geomFibreSum₃ ν`, `1 < ν`. -/
private theorem geomFibreSum₃_mul_sq_le {ν : ℝ} (hν : 1 < ν) {M N : ℝ} (hM : 0 < M)
    (hMN : M ≤ N) : geomFibreSum₃ ν N * M ^ 2 ≤ geomFibreSum₃ ν M * N ^ 2 := by
  have hr0 : 0 ≤ (ν ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_lt_one.trans hν).le 4)
  have hr1 : 0 < 1 - (ν ^ 4)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hν (by norm_num)))
  have hρ : 0 ≤ (ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) := div_nonneg hr0 hr1.le
  have hσ : 0 ≤ (ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) ^ 2 := div_nonneg hr0 (sq_nonneg _)
  rw [← sub_nonneg]
  have h : geomFibreSum₃ ν M * N ^ 2 - geomFibreSum₃ ν N * M ^ 2 =
      (N - M) * ((3 / 2 + 3 * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹))) * M * N +
        (1 + 6 * ((ν ^ 4)⁻¹ / (1 - (ν ^ 4)⁻¹) ^ 2)) * (N + M)) := by
    rw [geomFibreSum₃, geomFibreSum₃]
    ring
  rw [h]
  have hN : 0 < N := hM.trans_le hMN
  exact mul_nonneg (sub_nonneg.2 hMN) (add_nonneg
    (mul_nonneg (mul_nonneg (by linarith) hM.le) hN.le) (mul_nonneg (by linarith) (by linarith)))

/-- **The tail producer at degree three** (`1 < ν`): if `‖τ n‖ ≤ 1 / (κ |n|)` for every `n` with
`N₀ < |n|`, then off the head `|n| ≤ N₀`,
`‖τ n‖ * √S_3(n) ≤ √(q(N₀ + 1)) / (κ (N₀ + 1))`, `q = geomFibreSum₃ ν`; the bound is the
monotonicity of `q(N) / N²`. -/
theorem norm_mul_sqrt_tsum_fibreRatioSq_geom_three_le {E : Type*} [Norm E]
    (hν : 1 < (ν : ℝ)) (τ : ℤ → E) {κ : ℝ} (hκ : 0 < κ) (N₀ : ℕ)
    (hτ : ∀ n : ℤ, N₀ < n.natAbs → ‖τ n‖ ≤ 1 / (κ * n.natAbs)) :
    ∀ n : ℤ, N₀ < n.natAbs →
      ‖τ n‖ * √(∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 3 n k) ≤
        √(geomFibreSum₃ ν (N₀ + 1)) / (κ * (N₀ + 1)) := by
  intro n hn
  have hM : (0 : ℝ) < N₀ + 1 := by positivity
  have hMN : (N₀ : ℝ) + 1 ≤ n.natAbs := by exact_mod_cast hn
  have hN : (0 : ℝ) < n.natAbs := hM.trans_le hMN
  have key : √(geomFibreSum₃ ν n.natAbs) * (N₀ + 1) ≤ √(geomFibreSum₃ ν (N₀ + 1)) * n.natAbs := by
    have h := Real.sqrt_le_sqrt (geomFibreSum₃_mul_sq_le hν hM hMN)
    rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hM.le,
      Real.sqrt_sq hN.le] at h
  rw [(hasSum_fibreRatioSq_geom_three hν n).tsum_eq]
  refine (mul_le_mul_of_nonneg_right (hτ n hn) (Real.sqrt_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hκ.le]

end Geometric

end RadiiPolynomial.WeightedLp.Bilateral

end
