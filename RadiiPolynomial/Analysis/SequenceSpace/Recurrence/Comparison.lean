import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Balance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tridiagonal comparison for symmetric recurrences

The finite positive comparison solutions follow Młotkowski–Szwarc (2001),
Theorem 3, in the normalization of Kahler–Obermaier (arXiv:2603.17983v1, §3).
Symmetric monic triple coefficients allow comparison in steps of two without division.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Comparison

open RadiiPolynomial.Recurrence.Linearization

/-- Lower off-diagonal coefficient after passing to monic polynomials. -/
def b (c : ℕ → ℝ) (i : ℕ) : ℝ := (1 - c (i-1)) * c i

/-- For each degree cutoff, a positive Jacobi solution through that degree
with squared parameter bounded by all subsequent two-step diagonal entries. -/
def Admits (c : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ D : ℝ, ∃ q : ℕ → ℝ,
    0 < D ∧
    (∀ n : ℕ, m ≤ n → D ≤ b c n + b c (n+1)) ∧
    q 0 = 1 ∧ q 1 = Real.sqrt D ∧
    (∀ i : ℕ, i+2 ≤ m → q (i+2) = Real.sqrt D * q (i+1) - b c (i+1) * q i) ∧
    (∀ i : ℕ, i ≤ m → 0 < q i)

variable (c : ℕ → ℝ) (hc0 : c 0 = 0) (hlt : ∀ i, c i < 1)
    (hp : ∀ i, 0 < c (i+1))

/-- Leading-coefficient rescaling from the normalized to the monic basis. -/
private def r : ℕ → ℝ
  | 0 => 1
  | i+1 => r i * (1 - c i)

/-- Symmetric triple coefficients in the monic basis. -/
private def C (i j k : ℕ) : ℝ :=
  r c i * r c j * r c k * (d c k * mirror c (delta k) i j)

include hlt in
private theorem r_pos (i : ℕ) : 0 < r c i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact mul_pos ih (sub_pos.mpr (hlt i))

include hlt hp in
private theorem nonneg_of_C (i j k : ℕ) (h : 0 ≤ C c i j k) : 0 ≤ mirror c (delta k) i j := by
  unfold C at h
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right h
      (mul_pos (mul_pos (r_pos c hlt i) (r_pos c hlt j)) (r_pos c hlt k)))
    (d_pos c hlt hp k)

include hc0 hp in
private theorem b_nonneg (i : ℕ) (hi : c (i-1) < 1) : 0 ≤ b c i := by
  cases i with
  | zero => simp [b, hc0]
  | succ i => exact (mul_pos (sub_pos.mpr hi) (hp i)).le

private theorem swap12 (i j k : ℕ) : C c i j k = C c j i k := by
  rw [C, C, mirror_symm, mul_comm (r c i) (r c j)]

include hc0 hlt in
private theorem swap23 (i j k : ℕ) : C c i j k = C c i k j := by
  rw [C, C, weighted_swap c hc0 (fun n => (sub_pos.mpr (hlt n)).ne') i j k]
  ring

include hlt hp in
private theorem base (j k : ℕ) : 0 ≤ C c 0 j k := by
  unfold C
  apply mul_nonneg (mul_nonneg (mul_nonneg (r_pos c hlt 0).le (r_pos c hlt j).le)
    (r_pos c hlt k).le)
  apply mul_nonneg (d_pos c hlt hp k).le
  rw [mirror_symm]
  simp [mirror, extend, delta]
  split <;> simp

include hc0 in
private theorem lower (i : ℕ) : b c i * r c (i-1) = r c i * c i := by
  cases i with
  | zero => simp [b, hc0]
  | succ i => rw [b, Nat.succ_sub_one, r]; ring

include hc0 hlt in
private theorem transfer (i j k : ℕ) :
    C c (i+1) j k + b c i * C c (i-1) j k =
    C c i (j+1) k + b c j * C c i (j-1) k := by
  have h := sub_eq_zero.mp (mirror_rows c (delta k)
    (fun l => (sub_pos.mpr (hlt l)).ne') i j)
  unfold C
  simp only [r]
  linear_combination
    r c i * r c j * r c k * d c k * h +
    (r c j * r c k * d c k * mirror c (delta k) (i-1) j) * lower c hc0 i -
    (r c i * r c k * d c k * mirror c (delta k) i (j-1)) * lower c hc0 j

include hc0 hlt hp in
private theorem first (j k : ℕ) : 0 ≤ C c 1 j k := by
  have h := transfer c hc0 hlt 0 j k
  simp only [show b c 0 = 0 by simp [b, hc0], zero_mul, add_zero] at h
  rw [h]
  exact add_nonneg (base c hlt hp _ _) (mul_nonneg (b_nonneg c hc0 hp _ (hlt _))
    (base c hlt hp _ _))

include hc0 hlt in
private theorem transfer_sq (i j k : ℕ) :
    C c (i+2) j k + (b c i + b c (i+1)) * C c i j k +
      b c i * b c (i-1) * C c (i-2) j k =
    C c i (j+2) k + (b c j + b c (j+1)) * C c i j k +
      b c j * b c (j-1) * C c i (j-2) k := by
  have up := transfer c hc0 hlt (i+1) j k
  have right := transfer c hc0 hlt i (j+1) k
  have down := congrArg (fun t => b c i * t) (transfer c hc0 hlt (i-1) j k)
  have left := congrArg (fun t => b c j * t) (transfer c hc0 hlt i (j-1) k)
  rw [mul_add] at down
  rw [mul_add _ (C c i (j-1+1) k)] at left
  have di : b c i * C c (i-1+1) j k = b c i * C c i j k := by
    cases i <;> simp [b, hc0]
  have dj : b c j * C c i (j-1+1) k = b c j * C c i j k := by
    cases j <;> simp [b, hc0]
  rw [di] at down
  rw [dj] at left
  simp only [Nat.add_sub_cancel, show ∀ t : ℕ, t-1-1=t-2 by omega] at up down right left
  linear_combination up + down + right + left

include hc0 in
private theorem eval_sq {D : ℝ} (hD : 0 < D) {m : ℕ} {q : ℕ → ℝ}
    (h0 : q 0 = 1) (h1 : q 1 = Real.sqrt D)
    (hr : ∀ i : ℕ, i+2 ≤ m → q (i+2) = Real.sqrt D * q (i+1) - b c (i+1) * q i)
    (i : ℕ) (hi : i+2 ≤ m) :
    q (i+2) + (b c i + b c (i+1)) * q i + b c i * b c (i-1) * q (i-2) = D * q i := by
  have qr (j : ℕ) (hj : j+1 ≤ m) :
      q (j+1) = Real.sqrt D * q j - b c j * q (j-1) := by
    cases j with
    | zero => simp [b, hc0, h0, h1]
    | succ j => exact hr j hj
  have low : b c i * (Real.sqrt D * q (i-1) - b c (i-1) * q (i-2)) = b c i * q i := by
    cases i with
    | zero => simp [b, hc0]
    | succ i =>
      rw [Nat.succ_sub_one, show i+1-2 = i-1 by omega]
      exact congrArg (fun a => b c (i+1) * a) (qr i (by omega)).symm
  linear_combination hr i hi + Real.sqrt D * qr i (by omega) +
    q i * Real.sq_sqrt hD.le - low

include hc0 hlt hp in
private theorem comparison {m n l : ℕ}
    (earlier : ∀ i, i < m → ∀ j k, 0 ≤ C c i j k)
    {D : ℝ} {q : ℕ → ℝ} (hD : 0 < D)
    (hd : D ≤ b c n + b c (n+1)) (h0 : q 0 = 1) (h1 : q 1 = Real.sqrt D)
    (hr : ∀ i : ℕ, i+2 ≤ m → q (i+2) = Real.sqrt D * q (i+1) - b c (i+1) * q i)
    (hq : ∀ i : ℕ, i ≤ m → 0 < q i)
    (i : ℕ) (hi : i+2 ≤ m) :
    0 ≤ q i * C c (i+2) n l - q (i+2) * C c i n l := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hb (j : ℕ) : 0 ≤ b c j := b_nonneg c hc0 hp j (hlt _)
    have lowerTerm : 0 ≤ b c i * b c (i-1) *
        (q (i-2) * C c i n l - q i * C c (i-2) n l) := by
      by_cases hi2 : 2 ≤ i
      · apply mul_nonneg (mul_nonneg (hb _) (hb _))
        simpa only [Nat.sub_add_cancel hi2] using ih (i-2) (by omega) (by omega)
      · have hz : b c i * b c (i-1) = 0 := by
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [b, hc0]
        rw [hz, zero_mul]
    have hj := earlier i (by omega)
    have terms : 0 ≤ q i * (C c i (n+2) l + (b c n + b c (n+1) - D) * C c i n l +
        b c n * b c (n-1) * C c i (n-2) l) :=
      mul_nonneg (hq i (by omega)).le
        (add_nonneg (add_nonneg (hj _ _) (mul_nonneg (sub_nonneg.mpr hd) (hj _ _)))
          (mul_nonneg (mul_nonneg (hb _) (hb _)) (hj _ _)))
    have hs := transfer_sq c hc0 hlt i n l
    have he := eval_sq c hc0 hD h0 h1 hr i hi
    linear_combination terms + lowerTerm - q i * hs + C c i n l * he

include hc0 hlt hp in
private theorem least (h : Admits c) (m : ℕ) :
    ∀ n l, m ≤ n → m ≤ l → 0 ≤ C c m n l := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n l hn hl
    have earlier (i : ℕ) (hi : i < m) (j k : ℕ) : 0 ≤ C c i j k := by
      by_cases hij : i ≤ j
      · by_cases hik : i ≤ k
        · exact ih i hi j k hij hik
        rw [swap23 c hc0 hlt i j k, swap12 c i k j]
        exact ih k (by omega) i j (by omega) (by omega)
      by_cases hjk : j ≤ k
      · rw [swap12 c i j k]
        exact ih j (by omega) i k (by omega) hjk
      rw [swap23 c hc0 hlt i j k, swap12 c i k j]
      exact ih k (by omega) i j (by omega) (by omega)
    by_cases hm : 2 ≤ m
    · obtain ⟨D, q, hD, hd, h0, h1, hr, hq⟩ := h m hm
      have hs := comparison c hc0 hlt hp (l := l) earlier hD (hd n hn) h0 h1 hr hq
        (m-2) (by omega)
      rw [Nat.sub_add_cancel hm] at hs
      apply nonneg_of_mul_nonneg_right _ (hq (m-2) (by omega))
      exact (mul_nonneg (hq m le_rfl).le (earlier (m-2) (by omega) n l)).trans
        (sub_nonneg.mp hs)
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact base c hlt hp n l
    · exact first c hc0 hlt hp n l

include hc0 hlt hp in
/-- The tridiagonal comparison gives nonnegative product columns in every degree. -/
theorem nonnegative (h : Admits c) : Linearization.Nonnegative c := by
  intro i j k
  apply nonneg_of_C c hlt hp
  by_cases hij : i ≤ j
  · by_cases hik : i ≤ k
    · exact least c hc0 hlt hp h i j k hij hik
    rw [swap23 c hc0 hlt i j k, swap12 c i k j]
    exact least c hc0 hlt hp h k i j (by omega) (by omega)
  by_cases hjk : j ≤ k
  · rw [swap12 c i j k]
    exact least c hc0 hlt hp h j i k (by omega) hjk
  rw [swap23 c hc0 hlt i j k, swap12 c i k j]
  exact least c hc0 hlt hp h k i j (by omega) (by omega)

end RadiiPolynomial.Recurrence.Comparison
