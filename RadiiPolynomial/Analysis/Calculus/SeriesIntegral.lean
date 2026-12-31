import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Interval observations of absolutely convergent series

Mathlib's interval dominated convergence theorem gives termwise integration for
Banach-valued coefficients indexed by natural numbers. The modes here are real.
For scalar coefficients the best uniform truncation
constant per unit of omitted mass is determined by the individual signed integrals.
-/

noncomputable section

namespace RadiiPolynomial.SeriesIntegral

open MeasureTheory Set

variable {l r : ℝ} {φ : ℕ → ℝ → ℝ}

/-- Signed integral of one mode, with the orientation of the interval. -/
def moment (l r : ℝ) (φ : ℕ → ℝ → ℝ) (n : ℕ) := ∫ x in l..r, φ n x

/-- Integrate continuous modes bounded by one termwise against summable coefficients. -/
theorem analyze_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℕ → E} (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i x, x ∈ uIcc l r → |φ i x| ≤ 1)
    (ha : Summable (fun i => ‖a i‖)) :
    (∀ x ∈ uIcc l r, Summable (fun n => φ n x • a n)) ∧
    IntervalIntegrable (fun x => ∑' n, φ n x • a n) volume l r ∧
    HasSum (fun i => moment l r φ i • a i) (∫ x in l..r, ∑' n, φ n x • a n) := by
  have bound (n : ℕ) (x : ℝ) (hx : x ∈ uIcc l r) :
      ‖φ n x • a n‖ ≤ ‖a n‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ n x hx)
  have conv (x : ℝ) (hx : x ∈ uIcc l r) :
      Summable (fun n => φ n x • a n) :=
    ha.of_norm_bounded (fun n => bound n x hx)
  refine ⟨conv, ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_tsum (fun n => (hc n).continuousOn.smul continuousOn_const) ha bound
  · simp_rw [moment, ← intervalIntegral.integral_smul_const]
    exact intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖a n‖)
      (fun n => ((hc n).smul continuous_const).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun x hx => bound n x (uIoc_subset_uIcc hx))
      (Filter.Eventually.of_forall fun _ _ => ha) intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx => (conv x (uIoc_subset_uIcc hx)).hasSum)

/-- Scalar expansion in the given modes. -/
def read (φ : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n * φ n x

variable {a : ℕ → ℝ}

/-- Pointwise summability, integrability and the signed moment formula. -/
theorem analyze (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i x, x ∈ uIcc l r → |φ i x| ≤ 1)
    (ha : Summable (fun i => |a i|)) :
    (∀ x ∈ uIcc l r, Summable (fun n => a n * φ n x)) ∧
    IntervalIntegrable (read φ a) volume l r ∧
    HasSum (fun i => a i * moment l r φ i) (∫ x in l..r, read φ a x) := by
  unfold read
  simpa only [smul_eq_mul, mul_comm] using
    analyze_smul (a := a) hc hφ (by simpa only [Real.norm_eq_abs] using ha)

/-- A uniform tail bound on the observations prices the omitted coefficient mass. -/
theorem error {N : ℕ} {m C : ℝ} {b : ℕ → ℝ} {z : ℝ}
    (h : HasSum (fun n => a n * b n) z)
    (ht : HasSum (fun n => |a (n+N)|) m)
    (hc : ∀ i ≥ N, |b i| ≤ C) :
    |z - ∑ i ∈ Finset.range N, a i * b i| ≤ m * C := by
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hs := (summable_nat_add_iff N).mpr h.summable
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  rw [← (ht.mul_right C).tsum_eq]
  apply hs.norm.tsum_le_tsum _ (ht.mul_right C).summable
  intro i
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _ (Nat.le_add_left _ _)) (abs_nonneg _)

/-- An exact criterion. The right side quantifies over arbitrary signed records,
with the whole finite head retained and only one bound on their remainder. -/
theorem price_iff (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i x, x ∈ uIcc l r → |φ i x| ≤ 1) (N : ℕ) (C : ℝ) :
    (∀ i ≥ N, |moment l r φ i| ≤ C) ↔
    ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+N)|) m →
      |(∫ x in l..r, read φ a x) - ∑ i ∈ Finset.range N, a i * moment l r φ i| ≤ m * C := by
  constructor
  · intro col a m tail
    exact error (analyze hc hφ ((summable_nat_add_iff N).mp tail.summable)).2.2 tail col
  · intro all i hi
    let e := fun j : ℕ => if j = i then (1 : ℝ) else 0
    have tail : HasSum (fun n => |e (n+N)|) 1 := by
      have h : (fun n => |e (n+N)|) = fun n => if n = i - N then (1 : ℝ) else 0 := by
        funext n
        simp only [e, show n + N = i ↔ n = i - N by omega, apply_ite abs, abs_one, abs_zero]
      rw [h]
      exact hasSum_ite_eq (i - N) 1
    have z : (∑ j ∈ Finset.range N, e j * moment l r φ j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [e, ne_of_lt ((Finset.mem_range.mp hj).trans_le hi)]
    have read_e : read φ e = φ i := by
      funext x
      rw [read, tsum_eq_single i]
      · simp [e]
      · intro j hj
        simp [e, hj]
    have h := all e 1 tail
    rw [read_e, z, sub_zero, one_mul] at h
    exact h

end RadiiPolynomial.SeriesIntegral
