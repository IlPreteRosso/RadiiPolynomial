import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite witnesses for nonnegative linearization

Adapted from R. Szwarc (2003), Proposition 1 and Theorem 1, for the infinite
symmetric recurrence. Elimination expresses an evaluation on arbitrary arrays
as a sum of interior equations and boundary evaluations. Testing against
the impulse solutions identifies the boundary multipliers with the product
coefficients. Only the evaluation multipliers need to be nonnegative.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Linearization.Dual

open Finset

/-- Sites where elimination of the evaluation at (n,m) may use a row equation. -/
def Interior (n m i j : ℕ) : Prop :=
  j ≤ i ∧ j < m ∧ i + j < n + m ∧ n + j < i + m

/-- Finite sums of signed multiples of interior rows and nonnegative
multiples of evaluations in earlier columns. -/
inductive Cone (c : ℕ → ℝ) (n m : ℕ) : (Grid → ℝ) → Prop
  | earlier (i j : ℕ) (hj : j < m) : Cone c n m (fun u => u i j)
  | eqn (i j : ℕ) (h : Interior n m i j) (a : ℝ) :
      Cone c n m (fun u => a * row c i j u)
  | add {f g} : Cone c n m f → Cone c n m g → Cone c n m (fun u => f u + g u)
  | scale {f} (a : ℝ) : 0 ≤ a → Cone c n m f → Cone c n m (fun u => a * f u)

/-- Each lower-triangular evaluation above the boundary has a finite derivation. -/
def Witnesses (c : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, m ≤ n → 0 < m → Cone c n m (fun u => u n m)

private theorem nonneg_of_witnesses (c : ℕ → ℝ) (hw : Witnesses c)
    (u : ℕ → ℕ → ℝ) (symm : ∀ m n, u m n = u n m)
    (init : ∀ n, 0 ≤ u 0 n)
    (rows : ∀ m n, (1 - c m) * u (m+1) n + c m * u (m-1) n =
      (1 - c n) * u m (n+1) + c n * u m (n-1)) (m n : ℕ) : 0 ≤ u m n := by
  have H (j : ℕ) : ∀ i, j ≤ i → 0 ≤ u i j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro i hji
      by_cases hj : j = 0
      · subst j
        rw [symm]
        exact init i
      have sound (f : Grid → ℝ) (hf : Cone c i j f) : 0 ≤ f u := by
        induction hf with
        | earlier k l hl =>
          change 0 ≤ u k l
          by_cases hk : l ≤ k
          · exact ih l hl k hk
          rw [symm]
          exact ih k (by omega) l (by omega)
        | eqn k l _ a =>
          change 0 ≤ a * row c k l u
          simp only [row, rows k l, sub_self, mul_zero, le_refl]
        | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
        | scale _ ha _ h => exact mul_nonneg ha h
      exact sound _ (hw i j hji (by omega))
  by_cases h : n ≤ m
  · exact H n m h
  rw [symm]
  exact H m n (by omega)

/-- Elimination normal form, without a sign assumption on the boundary prices. -/
private inductive SpanRows (c : ℕ → ℝ) (n m : ℕ) : (Grid → ℝ) → Prop
  | base (i : ℕ) (hi : i ≤ n + m) : SpanRows c n m (fun u => u i 0)
  | eqn (i j : ℕ) (h : Interior n m i j) : SpanRows c n m (row c i j)
  | add {f g} : SpanRows c n m f → SpanRows c n m g → SpanRows c n m (fun u => f u + g u)
  | scale {f} (a : ℝ) : SpanRows c n m f → SpanRows c n m (fun u => a * f u)

private theorem eliminate (c : ℕ → ℝ) (hc : ∀ j, 1 - c j ≠ 0) (n m i j : ℕ)
    (h : j ≤ i) (hr : i+j ≤ n+m) (hl : n+j ≤ i+m) :
    SpanRows c n m (fun u => u i j) := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    cases j with
    | zero => exact .base i (by omega)
    | succ j =>
      have ht : Interior n m i j := by unfold Interior; omega
      have he : (fun u : Grid => u i (j+1)) =
          fun u => (1 - c j)⁻¹ * (((1 - c i) * u (i+1) j + c i * u (i-1) j) +
             (-c j) * u i (j-1) + (-1) * row c i j u) := by
        funext u
        unfold row
        symm
        apply mul_left_cancel₀ (hc j)
        rw [← mul_assoc, mul_inv_cancel₀ (hc j)]
        ring
      rw [he]
      apply SpanRows.scale
      apply SpanRows.add
      · apply SpanRows.add
        · apply SpanRows.add
          · exact .scale _ (ih j (by omega) (i+1) (by omega) (by omega) (by omega))
          · exact .scale _ (ih j (by omega) (i-1) (by omega) (by omega) (by omega))
        · exact .scale _ (ih (j-1) (by omega) i (by omega) (by omega) (by omega))
      · exact .scale _ (.eqn _ _ ht)

private theorem reduce (c : ℕ → ℝ) (hc : ∀ j, 1 - c j ≠ 0) (n m : ℕ) (hm : 0 < m)
    (f : Grid → ℝ) (hf : SpanRows c n m f)
    (t : ℝ) : Cone c n m (fun u =>
      t * (f u - ∑ k ∈ range (n+m+1), f (mirror c (delta k)) * u k 0)) := by
  induction hf generalizing t with
  | base i hi =>
    have he : (fun u : Grid => t * (u i 0 -
        ∑ k ∈ range (n+m+1), mirror c (delta k) i 0 * u k 0)) =
        fun u => (0 : ℝ) * row c n 0 u := by
      funext u
      simp [mirror, extend, delta, ite_mul, show i < n+m+1 by omega]
    rw [he]
    exact .eqn n 0 (by unfold Interior; omega) 0
  | eqn i j h =>
    simp only [mirror_rows _ _ hc, zero_mul, sum_const_zero, sub_zero]
    exact .eqn i j h t
  | @add f g _ _ ih ig =>
    simp only [add_mul, sum_add_distrib, add_sub_add_comm, mul_add]
    exact .add (ih t) (ig t)
  | @scale f a _ ih =>
    simp only [mul_assoc, ← mul_sum, ← mul_sub]
    simpa only [mul_assoc] using ih (t*a)

/-- Each product coefficient is nonnegative exactly when the target evaluations
admit triangular witnesses. The nonzero forward pivots allow elimination. -/
theorem nonnegative_iff_witnesses (c : ℕ → ℝ) (hc : ∀ i, 1 - c i ≠ 0) :
    Nonnegative c ↔ Witnesses c := by
  constructor
  · intro hp n m hmn hm
    have red := reduce c hc n m hm _ (eliminate c hc n m n m hmn (by omega) (by omega)) 1
    let q := fun k => mirror c (delta k) n m
    have hq (k : ℕ) : 0 ≤ q k := hp n m k
    have sums (s : Finset ℕ) : Cone c n m (fun u => ∑ k ∈ s, q k * u k 0) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        simpa only [zero_mul] using Cone.eqn (c := c) (n := n) (m := m) n 0
          (by unfold Interior; omega) 0
      | @insert k s hk ih =>
        simp only [sum_insert hk]
        exact .add (.scale _ (hq k) (.earlier _ _ hm)) ih
    have total := Cone.add red (sums (range (n+m+1)))
    simp only [q, one_mul, sub_add_cancel] at total
    exact total
  · intro hw i j k
    refine nonneg_of_witnesses c hw (mirror c (delta k)) (mirror_symm _ _) ?_ ?_ i j
    · intro n
      change 0 ≤ coeff c 0 n k
      rw [coeff_zero]
      split
      · exact zero_le_one
      · exact le_rfl
    · exact fun m n => sub_eq_zero.mp (mirror_rows c (delta k) hc m n)

/-- For coefficient mass the triangular criterion characterizes the
existence of a contractive recurrence model. Other weights use the
absolute column test. -/
theorem unit_iff_witnesses (c : ℕ → ℝ) (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0) :
    Nonempty (Model c unitWeight) ↔ Witnesses c :=
  (Model.unit_iff_nonnegative c h0 hc).trans (nonnegative_iff_witnesses c hc)

end RadiiPolynomial.Recurrence.Linearization.Dual
