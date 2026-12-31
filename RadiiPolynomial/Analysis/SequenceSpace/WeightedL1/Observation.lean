import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Basis
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal

/-!
# Sharp finite-head observations on weighted ℓ¹

The price per unit of omitted mass is tested on omitted atoms alone.
The observation can take values in an incomplete normed space.
-/

namespace RadiiPolynomial.WeightedBasis

open lpOneAlg

section Observation

variable {I : Type*} [DecidableEq I] {w : I → ℝ} [PosWeight w]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : Finset I) (F : Space w →L[ℝ] Y)

/-- The norm of the omitted observation is determined by the omitted atoms alone. -/
theorem observation_norm_le_iff {C : ℝ} (hC : 0 ≤ C) :
    ‖F.comp (tailProj (𝕜 := ℝ) H)‖ ≤ C ↔ ∀ i ∉ H, ‖F (atom w i)‖ ≤ C * w i := by
  rw [norm_le_iff _ hC]
  simp only [ContinuousLinearMap.comp_apply, atom, tailProj_single]
  constructor
  · intro h i hi
    simpa only [ite_eq_right hi] using h i
  intro h i
  split
  · rw [map_zero, norm_zero]
    exact mul_nonneg hC (PosWeight.weight_nonneg i)
  · exact h i ‹i ∉ H›

private theorem tail_twice (x : Space w) :
    tailProj (𝕜 := ℝ) H (tailProj (𝕜 := ℝ) H x) = tailProj (𝕜 := ℝ) H x := by
  refine ext_toRealSeq (funext fun i => ?_)
  by_cases hi : i ∈ H <;> simp only [toRealSeq_tailProj, hi, ite_true, ite_false]

/-- A finite-head error estimate holds exactly when every omitted observation
column meets the proposed weighted price. Testing on a single omitted atom
recovers its full price, even when the retained columns are arbitrarily large. -/
theorem observation_le_iff {C : ℝ} (hC : 0 ≤ C) :
    (∀ i ∉ H, ‖F (atom w i)‖ ≤ C * w i) ↔
      ∀ x : Space w, ‖F x - ∑ i ∈ H, toRealSeq x i • F (atom w i)‖ ≤
        C * ‖tailProj (𝕜 := ℝ) H x‖ := by
  have error (x : Space w) : F x - ∑ i ∈ H, toRealSeq x i • F (atom w i) =
      F (tailProj (𝕜 := ℝ) H x) := by
    rw [tailProj_eq_one_sub, sub_apply, one_apply_eq_self, headProj_eq_sum, map_sub, map_sum]
    simp only [map_smul, atom]
  simp only [error]
  constructor
  · intro h x
    have b := (F.comp (tailProj H)).le_of_opNorm_le ((observation_norm_le_iff H F hC).mpr h)
      (tailProj (𝕜 := ℝ) H x)
    rw [ContinuousLinearMap.comp_apply, tail_twice] at b
    exact b
  · intro h i hi
    have col := h (atom w i)
    rw [atom, tailProj_single, ite_eq_right hi, ← atom, norm_atom] at col
    exact col

/-- The observed head is a centre for all observations with the given tail budget. -/
theorem observation_enclosure {x a : Space w} {ε : ℝ}
    (hx : headProj (𝕜 := ℝ) H x = a) (ht : ‖tailProj (𝕜 := ℝ) H x‖ ≤ ε) :
    ‖F x - F a‖ ≤ ε * ‖F.comp (tailProj (𝕜 := ℝ) H)‖ := by
  rw [← hx, ← map_sub, mul_comm]
  have ht' : x - headProj (𝕜 := ℝ) H x = tailProj (𝕜 := ℝ) H x := by
    rw [tailProj_eq_one_sub, sub_apply, one_apply_eq_self]
  rw [ht']
  have b := (F.comp (tailProj H)).le_of_opNorm_le_of_le le_rfl ht
  rw [ContinuousLinearMap.comp_apply, tail_twice] at b
  exact b

/-- Even an arbitrary choice of centre cannot decrease the guaranteed radius.
Opposite omitted atoms suffice to test every proposed enclosure. -/
theorem observation_radius_le {a : Space w} (ha : headProj (𝕜 := ℝ) H a = a)
    {ε : ℝ} (hε : 0 ≤ ε) {z : Y} {r : ℝ}
    (cover : ∀ x : Space w, headProj (𝕜 := ℝ) H x = a →
      ‖tailProj (𝕜 := ℝ) H x‖ ≤ ε → ‖F x - z‖ ≤ r) :
    ε * ‖F.comp (tailProj (𝕜 := ℝ) H)‖ ≤ r := by
  have ta : tailProj (𝕜 := ℝ) H a = 0 := by
    rw [tailProj_eq_one_sub, sub_apply, one_apply_eq_self, ha, sub_self]
  have hr := (norm_nonneg _).trans (cover a ha (by rw [ta, norm_zero]; exact hε))
  rcases hε.eq_or_lt with he | he
  · rwa [← he, zero_mul]
  apply (le_div_iff₀' he).mp
  refine (observation_norm_le_iff H F (div_nonneg hr hε)).mpr fun i hi => ?_
  have hw := PosWeight.weight_pos (w := w) i
  let u := (ε / w i) • atom w i
  have hu : headProj (𝕜 := ℝ) H u = 0 := by
    unfold u
    rw [map_smul, atom, headProj_single, ite_eq_right hi, smul_zero]
  have tu : tailProj (𝕜 := ℝ) H u = u := by
    rw [tailProj_eq_one_sub, sub_apply, one_apply_eq_self, hu, sub_zero]
  have nu : ‖u‖ = ε := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε hw.le),
      norm_atom, div_mul_cancel₀ _ hw.ne']
  have hp := cover (a + u) (by rw [map_add, ha, hu, add_zero])
    (by rw [map_add, ta, tu, zero_add, nu])
  have hm := cover (a - u) (by rw [map_sub, ha, hu, sub_zero])
    (by rw [map_sub, ta, tu, zero_sub, norm_neg, nu])
  have hd := (norm_sub_le _ _).trans (add_le_add hp hm)
  rw [sub_sub_sub_cancel_right, map_add, map_sub, add_sub_sub_cancel, ← two_smul ℝ,
    norm_smul, Real.norm_ofNat, ← two_mul] at hd
  have hfu := (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hd
  dsimp [u] at hfu
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε hw.le),
    div_mul_eq_mul_div, div_le_iff₀ hw] at hfu
  rw [div_mul_eq_mul_div, le_div_iff₀' he]
  exact hfu

end Observation

/-- The tail norm after retaining the first N entries is exactly the omitted weighted mass. -/
theorem hasSum_tailProj_range {w : ℕ → ℝ} [PosWeight w] (N : ℕ) (x : Space w) :
    HasSum (fun n => |toRealSeq x (n + N)| * w (n + N))
      ‖tailProj (𝕜 := ℝ) (Finset.range N) x‖ := by
  let y := tailProj (𝕜 := ℝ) (Finset.range N) x
  have hs : HasSum (fun n => ‖y n‖) ‖y‖ := by
    rw [norm_eq_tsum y]
    exact (summable_norm y).hasSum
  have hz : ∑ n ∈ Finset.range N, ‖y n‖ = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [norm_eq_abs_toReal_mul_weight, toRealSeq_tailProj, ite_eq_left hn, norm_zero, zero_mul]
  have ht := (hasSum_nat_add_iff' N).mpr hs
  rw [hz, sub_zero] at ht
  simpa only [norm_eq_abs_toReal_mul_weight, Real.norm_eq_abs,
    WeightedScalar.fiberTrivialization_weight, y, toRealSeq_tailProj, Finset.mem_range,
    Nat.not_lt.mpr (Nat.le_add_left N _), ite_false] using ht

end RadiiPolynomial.WeightedBasis
