import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Division
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp division in a geometric norm

For weights νⁿ with ν ≥ 1 and cₙ increasing from zero to b ≤ 1/2 the price K is admissible exactly
when K ((1−b)ν − b/ν) ≥ 1. A failed inequality forces a positive drift along
both parities of the normalized column costs. For sufficiency use cₙ ≤ b.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis Filter Topology

variable {w : ℕ → ℝ} [PosWeight w] (c : ℕ → ℝ)
  (h0 : c 0 = 0) (hp : ∀ n, 0 ≤ c n) (hh : ∀ n, c n ≤ 1/2)
  {b ν : ℝ} (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n)

include hv in
private theorem gap_nonneg {a : ℝ} (ha : a ≤ 1/2) (ha0 : 0 ≤ a) :
    0 ≤ (1-a)*ν - a/ν := by
  have hv0 : 0 < ν := by linarith
  exact sub_nonneg.mpr ((div_le_self ha0 hv).trans
    ((show a ≤ 1-a by linarith).trans (le_mul_of_one_le_right (by linarith) hv)))

include hv hw hh in
omit [PosWeight w] in
private theorem price_step (n : ℕ) :
    (1-c (n+1))*ν * (divisionCost c w (n+2) / w (n+2)) =
      1 + c (n+1)/ν * (divisionCost c w n / w n) := by
  have hv0 : 0 < ν := by linarith
  have ha : 0 < 1 - c (n+1) := by linarith [hh (n+1)]
  rw [divisionCost_succ c (n+1), Nat.add_sub_cancel, hw, hw, hw, pow_succ ν (n+1), pow_succ ν n]
  field_simp

private theorem no_uniform_drift (r : ℕ → ℝ) (K δ : ℝ) (hd : 0 < δ)
    (hK : ∀ n, r n ≤ K) (h : ∀ᶠ n in atTop, r n + δ ≤ r (n+2)) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hi (m : ℕ) : r N + m * δ ≤ r (N+2*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.mul_succ, ← Nat.add_assoc]
      linarith [hN (N+2*m) (by omega)]
  obtain ⟨m, hm⟩ := exists_nat_gt ((K-r N)/δ)
  have hm' := (div_lt_iff₀ hd).mp hm
  linarith [hi m, hK (N+2*m)]

variable (mono : Monotone c) (ht : Tendsto c atTop (𝓝 b)) (K : ℝ) (hk : 0 ≤ K)

include hp hh hv hw ht in
omit [PosWeight w] in
private theorem gap_necessary (h : ∀ n, divisionCost c w n ≤ K*w n) :
    1 ≤ ((1-b)*ν - b/ν)*K := by
  by_contra! hbad
  have hv0 : 0 < ν := by linarith
  let r := fun n => divisionCost c w n / w n
  have hr (n : ℕ) : r n ≤ K := (div_le_iff₀ (by rw [hw]; positivity : 0 < w n)).mpr (h n)
  let d := (1 - ((1-b)*ν - b/ν)*K)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have lim : Tendsto (fun n => ((1-c n)*ν - c n/ν)*K) atTop
      (𝓝 (((1-b)*ν - b/ν)*K)) :=
    (((tendsto_const_nhds.sub ht).mul_const ν).sub (ht.div_const ν)).mul_const K
  have ev : ∀ᶠ n in atTop, ((1-c (n+1))*ν - c (n+1)/ν)*K < 1-d := by
    have hd' : ((1-b)*ν - b/ν)*K < 1-d := by dsimp [d]; linarith
    exact (tendsto_add_atTop_nat 1).eventually (lim.eventually (gt_mem_nhds hd'))
  apply no_uniform_drift r K (d/ν) (div_pos hd hv0) hr
  filter_upwards [ev] with n hn
  have ha : 0 < (1-c (n+1))*ν :=
    mul_pos (by linarith [hh (n+1)]) hv0
  have bound := mul_le_mul_of_nonneg_left (hr n) (gap_nonneg hv (hh (n+1)) (hp (n+1)))
  have eq : (1-c (n+1))*ν * r (n+2) = 1 + c (n+1)/ν * r n :=
    price_step c hh hv hw n
  have shift : (1-c (n+1))*ν * (d/ν) ≤ d := by
    rw [mul_assoc, mul_div_cancel₀ _ hv0.ne']
    exact mul_le_of_le_one_left hd.le (sub_le_self _ (hp _))
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add]
  linarith only [bound, eq, shift, hn]

include h0 hh hv hw mono ht hk in
/-- For a geometric weight the limiting coefficient decides the entire column test. -/
theorem divisionCost_geometric_iff :
    (∀ n, divisionCost c w n ≤ K*w n) ↔ 1 ≤ ((1-b)*ν - b/ν)*K := by
  have hp : ∀ n, 0 ≤ c n := fun n => h0 ▸ mono (Nat.zero_le n)
  refine ⟨gap_necessary c hp hh hv hw ht K, ?_⟩
  intro hgap
  have hv0 : 0 < ν := by linarith
  have hl : ∀ n, c n < 1 := fun n => by linarith [hh n]
  have budget : ∀ n, w n + c n * K * w (n-1) ≤ (1-c n) * K * w (n+1) := by
    intro n
    have hcb : c n ≤ b := ge_of_tendsto ht (eventually_atTop.2
      ⟨n, fun j hj => mono hj⟩)
    have hlocal : 1 ≤ ((1-c n)*ν - c n/ν)*K := by
      apply hgap.trans
      exact mul_le_mul_of_nonneg_right (sub_le_sub
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hcb _) hv0.le)
        (div_le_div_of_nonneg_right hcb hv0.le)) hk
    cases n with
    | zero =>
      rw [h0, zero_mul, zero_mul, add_zero, hw, hw, pow_zero, pow_one]
      rw [h0, zero_div, sub_zero] at hlocal
      linarith
    | succ j =>
      rw [Nat.add_sub_cancel, hw, hw, hw, pow_succ ν (j+1), pow_succ ν j]
      have h := mul_le_mul_of_nonneg_right hlocal (show 0 ≤ ν^j * ν by positivity)
      have hx : c (j+1)/ν * K * (ν^j * ν) = c (j+1)*K*ν^j := by field_simp
      rw [one_mul, sub_mul, sub_mul, hx] at h
      linarith only [h]

  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [divisionCost_zero]
      exact mul_nonneg hk (PosWeight.weight_pos _).le
    | succ k =>
      rw [divisionCost_succ]
      apply (div_le_iff₀ (sub_pos.mpr (hl k))).mpr
      have e := mul_le_mul_of_nonneg_left (ih (k-1) (by omega)) (hp k)
      linarith only [budget k, e]

include h0 hh hv hw mono ht hk in
/-- The sharp geometric division bound, including the obstruction when the gap vanishes. -/
theorem division_geometric_iff :
    (∃ Q : Space w →L[ℝ] Space w, Q (atom w 0) = 0 ∧
      (∀ n, Q (generatorColumn c w n) = atom w n) ∧
      ‖Q‖ ≤ K) ↔ 1 ≤ ((1-b)*ν - b/ν)*K :=
  (exists_division_iff c (fun n => h0 ▸ mono (Nat.zero_le n))
    (fun n => by linarith [hh n]) K hk).trans
    (divisionCost_geometric_iff c h0 hh hv hw mono ht K hk)

end RadiiPolynomial.Recurrence
