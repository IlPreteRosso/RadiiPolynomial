import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Positivity of linearization coefficients from normalized recurrence rows

Fix one output coefficient u(m, n) of Pₘ Pₙ. A triangular maximum principle
propagates positivity from the bottom row. Summing alternate entries leaves
two boundary terms and interior coefficients at least one. Their excess bounds the contribution of the
subtracted previous row before division by the forward coefficient.

Adapted from Szwarc, *Orthogonal polynomials and a discrete boundary value
problem I* (1992), Theorems 1 and 3. The proof here allows zero backward
coefficients, including the recurrence of powers.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence.Linearization

open Finset

private theorem flux (b x : ℕ → ℝ) (mono : Monotone b) (hx : ∀ i, 0 ≤ x i)
    (r : ℕ) :
    b 0 * x 0 + (∑ i ∈ range r, x (i+1)) + (1 - b r) * x (r+1) ≤
    ∑ i ∈ range (r+1), ((1 - b i) * x (i+1) + b i * x i) := by
  induction r with
  | zero => simp [add_comm]
  | succ r ih =>
    rw [sum_range_succ, sum_range_succ _ (r+1)]
    linarith only [ih, mul_le_mul_of_nonneg_right (mono (Nat.le_succ r)) (hx (r+1))]

private theorem nextBlock (a : ℝ) (ha : a ≤ 1/2)
    (b x y z : ℕ → ℝ) (mono : Monotone b)
    (hl : a ≤ b 0) (hb : ∀ i, b i ≤ 1/2) (hx : ∀ i, 0 ≤ x i)
    (prev : ∀ r, a * (∑ i ∈ range r, y i) ≤ a * (∑ i ∈ range (r+1), x i))
    (rows : ∀ i, (1 - a) * z i + a * y i = (1 - b i) * x (i+1) + b i * x i)
    (r : ℕ) : (∑ i ∈ range r, x (i+1)) ≤ ∑ i ∈ range (r+1), z i := by
  have hf := flux b x mono hx r
  simp_rw [← rows, sum_add_distrib, ← mul_sum] at hf
  have h := prev (r+1)
  rw [sum_range_succ x (r+1), sum_range_succ' x r] at h
  have hr : a ≤ 1 - b r := by linarith [hb r]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - a by linarith)
  linarith only [hf, h, mul_le_mul_of_nonneg_right hl (hx 0),
    mul_le_mul_of_nonneg_right hr (hx (r+1))]

/-- For a nondecreasing backward coefficient from zero to at most one half,
symmetric rows with nonnegative bottom edge stay nonnegative. -/
theorem nonneg_of_symmetric_rows (c : ℕ → ℝ) (h0 : c 0 = 0) (mono : Monotone c)
    (hh : ∀ n, c n ≤ 1/2)
    (u : ℕ → ℕ → ℝ) (symm : ∀ m n, u m n = u n m)
    (init : ∀ n, 0 ≤ u 0 n)
    (rows : ∀ m n, (1 - c m) * u (m+1) n + c m * u (m-1) n =
      (1 - c n) * u m (n+1) + c n * u m (n-1)) (m n : ℕ) : 0 ≤ u m n := by
  have H (i : ℕ) : ∀ d, i ≤ d → 0 ≤ u i d ∧
      ∀ r, c i * (∑ j ∈ range r, u (i-1) (d+1+2*j)) ≤
        c i * (∑ j ∈ range (r+1), u i (d+2*j)) := by
    induction i with
    | zero =>
      intro d _
      exact ⟨init d, by simp [h0]⟩
    | succ i ih =>
      rintro (_|d) hd
      · omega
      have h := ih d (by omega)
      have block := nextBlock (c i) (hh i)
        (fun j => c (d+1+2*j)) (fun j => u i (d+2*j))
        (fun j => u (i-1) (d+1+2*j)) (fun j => u (i+1) (d+1+2*j))
        (fun _ _ h => mono (by omega)) (mono (by omega)) (fun _ => hh _)
        (fun j => (ih _ (by omega)).1) h.2 (by
          intro j
          rw [rows, show d+1+2*j+1 = d+2*(j+1) by omega, show d+1+2*j-1 = d+2*j by omega])
      refine ⟨by simpa using block 0, ?_⟩
      intro r
      apply mul_le_mul_of_nonneg_left _ (h0 ▸ mono (Nat.zero_le (i+1)))
      have he (j : ℕ) : d+2*(j+1) = d+1+1+2*j := by omega
      simpa only [he, Nat.succ_eq_add_one, Nat.add_sub_cancel] using block r
  rcases le_total m n with h | h
  · exact (H _ _ h).1
  rw [symm]
  exact (H _ _ h).1

/-- Intertwining the two recurrence rows propagates unit mass and the degree bound. -/
theorem mass_support (c : ℕ → ℝ) (hc : ∀ n, 1 - c n ≠ 0)
    (u : ℕ → ℕ → ℕ → ℝ)
    (init : ∀ n k, u 0 n k = if k=n then 1 else 0)
    (hrec : ∀ m n k, (1-c m)*u (m+1) n k+c m*u (m-1) n k =
      (1-c n)*u m (n+1) k+c n*u m (n-1) k) :
    ∀ m n, HasSum (u m n) 1 ∧ ∀ k, m+n<k → u m n k=0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      intro n
      constructor
      · rw [funext (init n)]
        exact hasSum_ite_eq n (1 : ℝ)
      · intro k hk
        rw [init, ite_eq_right (by omega)]
    | succ m =>
      intro n
      have hm := hc m
      have hp := ih m (by omega) (n+1)
      have hn := ih m (by omega) (n-1)
      have hb := ih (m-1) (by omega) n
      constructor
      · apply (hasSum_mul_left_iff hm).mp
        have hs := ((hp.1.mul_left (1-c n)).add (hn.1.mul_left (c n))).sub
          (hb.1.mul_left (c m))
        have he : (fun k => (1-c m)*u (m+1) n k) =
            fun k => (1-c n)*u m (n+1) k+c n*u m (n-1) k-c m*u (m-1) n k :=
          funext fun k => eq_sub_of_add_eq (hrec m n k)
        rw [he]
        simpa only [mul_one, sub_add_cancel] using hs
      · intro k hk
        have h := hrec m n k
        rw [hp.2 k (by omega), hn.2 k (by omega), hb.2 k (by omega),
          mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hm

/-- Positive columns of unit mass supported up to i+j admit any nondecreasing submultiplicative weight. -/
theorem cost (u : ℕ → ℕ → ℕ → ℝ)
    (mass : ∀ m n, HasSum (u m n) 1 ∧ ∀ k, m+n<k → u m n k=0)
    (nn : ∀ m n k, 0 ≤ u m n k)
    (w : ℕ → ℝ) (hw : Monotone w) (hs : ∀ i j, w (i+j) ≤ w i*w j)
    (m n : ℕ) :
    ∑' k, |u m n k| * w k ≤ w m*w n := by
  obtain ⟨hm, ht⟩ := mass m n
  have hsummable : Summable (fun k => |u m n k| * w k) := by
    apply summable_of_ne_finset_zero (s := Finset.range (m+n+1))
    intro k hk
    simp [ht k (by rw [Finset.mem_range] at hk; omega)]
  have hb := hm.mul_right (w m*w n)
  rw [one_mul] at hb
  refine (hsummable.tsum_le_tsum ?_ hb.summable).trans_eq hb.tsum_eq
  intro k
  simp only [abs_of_nonneg (nn m n k)]
  by_cases hk : k ≤ m+n
  · exact mul_le_mul_of_nonneg_left ((hw hk).trans (hs m n)) (nn m n k)
  · simp [ht k (lt_of_not_ge hk)]

end RadiiPolynomial.Recurrence.Linearization
