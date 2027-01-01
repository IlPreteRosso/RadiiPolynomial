import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Columns

/-!
# Detailed balance for symmetric recurrences

The boundary identity intertwines the shifts on the two indices of the weighted kernel.
The row recursion propagates this identity even when some weights vanish.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Linearization

/-- Boundary weights for the recurrence, normalized at the constant mode. -/
def d (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => c (i+1) * d c i / (1 - c i)

/-- Strictly positive backward steps away from zero give positive boundary weights. -/
theorem d_pos (c : ℕ → ℝ) (hlt : ∀ i, c i < 1) (hp : ∀ i, 0 < c (i+1))
    (i : ℕ) : 0 < d c i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact div_pos (mul_pos (hp i) ih) (sub_pos.mpr (hlt i))

/-- Adjacent boundary weights balance the forward and backward shifts. -/
theorem balance (c : ℕ → ℝ) (hc : ∀ i, 1 - c i ≠ 0) (i : ℕ) :
    (1 - c i) * d c (i+1) = c (i+1) * d c i := by
  rw [d, mul_div_cancel₀ _ (hc i)]

namespace Exchange

private def kernel (c : ℕ → ℝ) (i j k : ℕ) : ℝ := d c k * mirror c (delta k) i j

private def act (c : ℕ → ℝ) (f : Grid) (j k : ℕ) : ℝ :=
  (1 - c j) * f (j+1) k + c j * f (j-1) k

private def other (c : ℕ → ℝ) (f : Grid) (j k : ℕ) : ℝ :=
  (1 - c k) * f j (k+1) + c k * f j (k-1)

private def Commutes (c : ℕ → ℝ) (f : Grid) : Prop := act c f = other c f

private theorem initial (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0) :
    Commutes c (kernel c 0) := by
  have init (j k : ℕ) : kernel c 0 j k = d c k * delta k j := by
    unfold kernel
    rw [mirror_symm c _ 0 j]
    simp [mirror, extend]
  funext j k
  simp only [act, other, init, delta]
  rcases lt_trichotomy j k with h | h | h
  · by_cases h' : k = j+1
    · subst k
      rw [Nat.add_sub_cancel]
      simp only [ite_true, ite_eq_right (show j+1 ≠ j-1 by omega),
        ite_eq_right (show j+1+1 ≠ j by omega), mul_zero, zero_add, add_zero, mul_one]
      exact balance c hc j
    simp [h', show k ≠ j-1 by omega, show k+1 ≠ j by omega, show k-1 ≠ j by omega]
  · subst k
    cases j with
    | zero => simp [hc0]
    | succ j => simp
  · by_cases h' : j = k+1
    · subst j
      rw [Nat.add_sub_cancel]
      simp only [ite_true, ite_eq_right (show k ≠ k+1+1 by omega),
        ite_eq_right (show k-1 ≠ k+1 by omega), mul_zero, zero_add, add_zero, mul_one]
      exact (balance c hc k).symm
    simp [show k ≠ j+1 by omega, show k ≠ j-1 by omega, Ne.symm h', show k-1 ≠ j by omega]

private theorem commute_step (c : ℕ → ℝ) (f g : Grid) (hf : Commutes c f)
    (hg : Commutes c g) (a b : ℝ) :
    Commutes c (fun j k => (act c f j k - a * g j k) / b) := by
  funext j k
  change (1 - c j) * ((act c f (j+1) k - a * g (j+1) k) / b) +
      c j * ((act c f (j-1) k - a * g (j-1) k) / b) =
    (1 - c k) * ((act c f j (k+1) - a * g j (k+1)) / b) +
      c k * ((act c f j (k-1) - a * g j (k-1)) / b)
  have H := congrFun (congrFun (show act c g = other c g from hg) j) k
  unfold act other at H
  calc
    _ = ((act c (act c f) j k) - a * ((1-c j)*g (j+1) k + c j*g (j-1) k)) / b := by
      unfold act
      ring
    _ = _ := by
      rw [H, show act c (act c f) j k = other c (act c f) j k by
        rw [show act c (act c f) j k = act c (other c f) j k by rw [← show act c f = other c f from hf]]
        unfold act other
        ring]
      unfold other
      ring

private theorem advance (c : ℕ → ℝ) (hc : ∀ i, 1 - c i ≠ 0) (i : ℕ) :
    kernel c (i+1) = fun j k =>
      (act c (kernel c i) j k - c i * kernel c (i-1) j k) / (1 - c i) := by
  funext j k
  have hr := mirror_rows c (delta k) hc i j
  unfold row at hr
  apply (eq_div_iff (hc i)).mpr
  unfold act kernel
  calc
    _ = d c k * ((1 - c i) * mirror c (delta k) (i+1) j +
          c i * mirror c (delta k) (i-1) j) - c i * (d c k * mirror c (delta k) (i-1) j) := by ring
    _ = _ := by rw [sub_eq_zero.mp hr]; ring

private theorem commutes_kernel (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0)
    (i : ℕ) : Commutes c (kernel c i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact initial c hc0 hc
    | succ i =>
      rw [advance c hc i]
      exact commute_step c _ _ (ih i (by omega)) (ih (i-1) (by omega)) _ _

end Exchange

open Exchange

/-- The weighted impulse solution is symmetric in the second input and the output. -/
theorem weighted_swap (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0)
    (i j k : ℕ) : d c k * mirror c (delta k) i j = d c j * mirror c (delta j) i k := by
  change kernel c i j k = kernel c i k j
  induction i using Nat.strong_induction_on generalizing j k with
  | ind i ih =>
    cases i with
    | zero =>
      unfold kernel
      rw [mirror_symm c _ 0 j, mirror_symm c _ 0 k]
      by_cases h : j = k
      · rw [h]
      simp [mirror, extend, delta, h, Ne.symm h]
    | succ i =>
      rw [advance c hc i]
      dsimp only
      conv_lhs => rw [show act c (kernel c i) = other c (kernel c i) from commutes_kernel c hc0 hc i]
      unfold other act
      rw [ih i (by omega) j (k+1), ih i (by omega) j (k-1), ih (i-1) (by omega) j k]

/-- With positive weights, exchanging the second input and the output preserves nonnegativity. -/
theorem nonneg_swap (c : ℕ → ℝ) (hc0 : c 0 = 0) (hlt : ∀ i, c i < 1)
    (hp : ∀ i, 0 < c (i+1)) (i j k : ℕ) (h : 0 ≤ mirror c (delta j) i k) :
    0 ≤ mirror c (delta k) i j := by
  apply nonneg_of_mul_nonneg_right _ (d_pos c hlt hp k)
  rw [weighted_swap c hc0 (fun i => (sub_pos.mpr (hlt i)).ne')]
  exact mul_nonneg (d_pos c hlt hp j).le h

end RadiiPolynomial.Recurrence.Linearization
