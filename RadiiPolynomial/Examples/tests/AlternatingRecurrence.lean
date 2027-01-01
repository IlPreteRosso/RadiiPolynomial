import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Rational pivot comparison for the geometric instance of Kahler–Obermaier,
arXiv:2603.17983v1, Theorem 2.1. We bound both phases with one parity invariant. -/

noncomputable section
namespace RadiiPolynomial.Tests.Alternating

open RadiiPolynomial.Recurrence.Comparison

private def s (i : ℕ) : ℝ := (1/5 : ℝ)^i

/-- Geometric row with large entries on positive indices of the same parity as `p`. -/
def phase (p i : ℕ) : ℝ :=
  if i = 0 then 0 else if i%2 = p%2 then 1 - s i else s i

theorem phase_zero (p : ℕ) : phase p 0 = 0 := by simp [phase]

private theorem s_pos (i : ℕ) : 0 < s i := by unfold s; positivity

private theorem s_le {i j : ℕ} (h : i ≤ j) : s j ≤ s i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem s_step (i : ℕ) : s (i+1) = s i / 5 := by
  unfold s
  rw [pow_succ]
  ring

private theorem s_small {i : ℕ} (hi : 1 ≤ i) : s i ≤ 1/5 := by
  simpa [s] using s_le hi

theorem phase_mem (p : ℕ) {i : ℕ} (hi : 1 ≤ i) : 0 < phase p i ∧ phase p i < 1 := by
  have hp := s_pos i
  have hs := s_small hi
  simp only [phase, ite_eq_right (show i ≠ 0 by omega)]
  split <;> constructor <;> linarith

private theorem b_nn (p i : ℕ) : 0 ≤ b (phase p) i := by
  cases i with
  | zero => simp [b, phase_zero]
  | succ j =>
    simp only [b, Nat.add_sub_cancel]
    apply mul_nonneg _ (phase_mem p (show 1 ≤ j+1 by omega)).1.le
    cases j with
    | zero => simp [phase_zero]
    | succ j => exact sub_nonneg.mpr (phase_mem p (Nat.succ_pos j)).2.le

private theorem edge (p j : ℕ) (hj : 1 ≤ j) (h : (j+1)%2 = p%2) :
    1 - 6 * s (j+1) ≤ b (phase p) (j+1) := by
  have he : j%2 ≠ p%2 := by omega
  simp only [b, Nat.add_sub_cancel, phase, ite_eq_right (show j ≠ 0 by omega),
    Nat.succ_ne_zero, ↓reduceIte, he, h, s_step]
  nlinarith [sq_nonneg (s j)]

private def E (p : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 2*δ else if i%2 = p%2 then 2*δ / s i else 2*δ

private theorem e_range (p k : ℕ) (hk : 2 ≤ k) (hp : k%2 = p%2)
    (i : ℕ) (hi : i < k) : 0 ≤ E p (6*s k) i ∧ E p (6*s k) i ≤ 12/25 := by
  have h0 := s_pos k
  have h2 : s k ≤ 1/25 := by
    have := s_le hk
    norm_num [s] at this ⊢
    exact this
  by_cases hs : i%2 = p%2 ∧ i ≠ 0
  · rw [E, ite_eq_right hs.2, ite_eq_left hs.1]
    have hki : s k ≤ s (i+2) := s_le (by omega)
    rw [s_step, s_step] at hki
    exact ⟨by have := s_pos i; positivity, (div_le_iff₀ (s_pos i)).mpr (by linarith)⟩
  · have he : E p (6*s k) i = 2*(6*s k) := by
      by_cases h : i = 0
      · simp [E,h]
      · simp [E,h, show i%2 ≠ p%2 by tauto]
    rw [he]
    constructor <;> linarith

private theorem strong_step (s δ : ℝ) (hs : 0 < s) (hd : 0 ≤ δ) (h : 4*δ ≤ s) :
    (1-s)*(2*δ) ≤ (2*δ/s-δ)*s*(1-2*δ) := by
  rw [sub_mul _ δ s, div_mul_cancel₀ _ hs.ne']
  nlinarith [mul_nonneg hd (sub_nonneg.mpr h), mul_nonneg hs.le (sq_nonneg δ)]

private theorem weak_step (s δ e : ℝ) (hs : s ≤ 1/5) (hd : 0 ≤ δ)
    (he : e ≤ 12/25) (hp : s * e ≤ 2*δ/5) :
    s*e ≤ (2*δ-δ)*(1-s)*(1-e) := by
  calc
    _ ≤ δ*(4/5)*(13/25) := by linarith
    _ ≤ _ := by
      rw [show 2*δ-δ = δ by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hd) (by linarith)
        (by norm_num) (mul_nonneg hd (by linarith))

private theorem e_step (p k : ℕ) (hk : 2 ≤ k) (hp : k%2 = p%2)
    (j : ℕ) (hj : j+1 < k) :
    phase p (j+1)*E p (6*s k) j ≤
      (E p (6*s k) (j+1)-6*s k)*(1-phase p (j+1))*(1-E p (6*s k) j) := by
  have hd : 0 ≤ 6*s k := by have := s_pos k; positivity
  have h1 : j+1 ≠ 0 := by omega
  by_cases h : (j+1)%2 = p%2
  · have hw : E p (6*s k) j = 2*(6*s k) := by
      simp [E, show j%2 ≠ p%2 by omega]
    rw [hw, E, ite_eq_right h1, ite_eq_left h, show phase p (j+1) = 1 - s (j+1) by simp [phase,h], sub_sub_cancel]
    have hki : s k ≤ s (j+1+2) := s_le (by omega)
    rw [s_step (j+1+1), s_step (j+1)] at hki
    exact strong_step _ _ (s_pos _) hd (by linarith)
  · have hw : s (j+1) * E p (6*s k) j ≤ 2*(6*s k)/5 := by
      by_cases hj0 : j = 0
      · subst j
        norm_num [E,s]
        exact le_of_eq (by ring)
      · rw [E, ite_eq_right hj0, ite_eq_left (show j%2 = p%2 by omega), s_step]
        have := s_pos j
        exact le_of_eq (by field_simp)
    have eq : E p (6*s k) (j+1) = 2*(6*s k) := by simp [E,h]
    rw [eq, show phase p (j+1) = s (j+1) by simp [phase,h]]
    exact weak_step _ _ _ (s_small (by omega)) hd (e_range p k hk hp j (by omega)).2 hw

private theorem compare_step {c d e δ r x y : ℝ}
    (hl : 0 < r) (hl2 : r^2 = 1-δ) (hd : 0 ≤ δ)
    (hc : 0 < c) (he : 0 ≤ e) (he' : e < 1)
    (hy : 0 < y) (hi : (1-e)*y ≤ r*x)
    (hs : c*e ≤ (d-δ)*(1-c)*(1-e)) :
    (1-d)*(1-c)*x ≤ r*(r*x - c*y) := by
  have h : (1-δ)*c ≤ ((1-δ)-(1-d)*(1-c))*(1-e) := by
    linarith only [hs, mul_nonneg hd (mul_nonneg hc.le he)]
  have hpos := mul_pos (show 0 < 1-δ by rw [← hl2]; positivity) hc
  have ha : 0 < (1-δ)-(1-d)*(1-c) :=
    pos_of_mul_pos_left (lt_of_lt_of_le hpos h) (by linarith)
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right h hy.le, mul_le_mul_of_nonneg_left hi ha.le,
    congrArg (fun z : ℝ => z * (c*y)) hl2, congrArg (fun z : ℝ => z * (r*x)) hl2]

private def Q (c : ℕ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => r
  | i+2 => r * Q c r (i+1) - b c (i+1) * Q c r i

private theorem pos_chain (p k : ℕ) (hk : 2 ≤ k) (hp : k%2 = p%2)
    (r : ℝ) (hl : 0 < r) (hl2 : r^2 = 1 - 6*s k)
    (j : ℕ) (hj : j < k) :
    0 < Q (phase p) r j ∧
    (1-E p (6*s k) j)*(1-phase p j)*Q (phase p) r j ≤ r * Q (phase p) r (j+1) := by
  induction j with
  | zero =>
    simp only [Q, phase_zero, E, ↓reduceIte]
    constructor
    · norm_num
    · linarith [s_pos k]
  | succ j ih =>
    obtain ⟨hq,hr⟩ := ih (by omega)
    obtain ⟨he,hu⟩ := e_range p k hk hp j (by omega)
    have ha : 0 < 1 - phase p j := by
      cases j with
      | zero => simp [phase_zero]
      | succ i => exact sub_pos.mpr (phase_mem p (Nat.succ_pos i)).2
    have hy := mul_pos ha hq
    have hq' : 0 < Q (phase p) r (j+1) :=
      pos_of_mul_pos_right (lt_of_lt_of_le
        (mul_pos (mul_pos (show 0 < 1 - E p (6*s k) j by linarith) ha) hq) hr) hl.le
    refine ⟨hq', ?_⟩
    have hc := phase_mem p (Nat.succ_pos j)
    rw [Q, b, Nat.add_sub_cancel, mul_comm (1-phase p j), mul_assoc (phase p (j+1))]
    exact compare_step hl hl2 (by have := s_pos k; positivity) hc.1 he
      (by linarith) hy (by rwa [← mul_assoc]) (e_step p k hk hp j hj)

/-- Both choices of parity admit positive tridiagonal comparisons. -/
theorem admits (p : ℕ) : Admits (phase p) := by
  intro m hm
  obtain ⟨k,hmk,hkm,hp⟩ : ∃ k : ℕ, m ≤ k ∧ k ≤ m+1 ∧ k%2 = p%2 := by
    by_cases he : m%2 = p%2
    · exact ⟨m,le_rfl,by omega,he⟩
    · exact ⟨m+1,by omega, le_rfl,by omega⟩
  have hk := hm.trans hmk
  have hD : 0 < 1 - 6*s k := by
    have h := s_le hk
    have hs : s 2 = 1/25 := by norm_num [s]
    linarith
  let r := Real.sqrt (1-6*s k)
  have hr : 0 < r := Real.sqrt_pos.mpr hD
  have hr2 : r^2 = 1-6*s k := Real.sq_sqrt hD.le
  refine ⟨_, Q (phase p) r, hD, ?_, rfl, rfl, fun _ _ => by rw [Q], ?_⟩
  · intro n hn
    by_cases h : n%2 = p%2
    · have he : 1 - 6*s n ≤ b (phase p) n := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
          edge p (n-1) (by omega) (by omega)
      linarith only [he, s_le (show k ≤ n by omega), b_nn p (n+1)]
    · linarith only [edge p n (by omega) (by omega), s_le (show k ≤ n+1 by omega), b_nn p n]
  · intro i hi
    cases i with
    | zero => simp [Q]
    | succ j =>
      have hj : j < k := by omega
      obtain ⟨hq,he⟩ := pos_chain p k hk hp r hr hr2 j hj
      have h1 : 0 < 1 - E p (6*s k) j := by linarith [(e_range p k hk hp j hj).2]
      have ha : 0 < 1 - phase p j := by
        cases j with
        | zero => simp [phase_zero]
        | succ i => exact sub_pos.mpr (phase_mem p (Nat.succ_pos i)).2
      exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos h1 ha) hq) he) hr.le

theorem lt_one (p i : ℕ) : phase p i < 1 := by
  cases i with
  | zero => simp [phase_zero]
  | succ j => exact (phase_mem p (Nat.succ_pos j)).2

end RadiiPolynomial.Tests.Alternating
