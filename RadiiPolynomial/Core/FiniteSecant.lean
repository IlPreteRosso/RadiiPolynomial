import RadiiPolynomial.Core.FixedPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Local secant bounds and zero detection

A strict contraction bound for `x ↦ x - A (f x)` on a neighborhood implies
that the range of the linear return contains a neighborhood. For a square
finite-dimensional return this proves injectivity directly from the secants.
-/
open Metric Set Filter
open scoped Topology NNReal

namespace RadiiPolynomial
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup F] [Module ℝ F]

/-- A linear return that approximates the identity through `f` in local
secants must be onto. No continuity of `f` or norm on its output is required. -/
theorem surjective_of_return_secants (A : F →ₗ[ℝ] E) (f : E → F)
    {c : E} {r : ℝ} {q : ℝ≥0} (hr : 0 < r) (hq : q < 1)
    (h : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      ‖(x - A (f x)) - (y - A (f y))‖ ≤ q * ‖x - y‖) :
    Function.Surjective A := by
  have approx : ApproximatesLinearOn (fun x => A (f x)) (ContinuousLinearMap.id ℝ E)
      (closedBall c r) q := by
    intro x hx y hy
    rw [ContinuousLinearMap.id_apply, ← norm_neg]
    convert h x hx y hy using 2
    abel
  let rightInv : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse :=
    ⟨id, 1, fun x => by simp, fun _ => rfl⟩
  have himage := approx.image_mem_nhds rightInv (closedBall_mem_nhds c hr)
    (Or.inr (by simpa [rightInv] using hq))
  apply LinearMap.range_eq_top.mp
  apply A.range.eq_top_of_nonempty_interior'
  refine ⟨A (f c), mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset himage ?_)⟩
  rintro _ ⟨x, _, rfl⟩
  exact ⟨f x, rfl⟩

/-- In square finite dimension the same secant estimate detects raw zeros. -/
theorem injective_of_return_secants [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (f : E → E)
    {c : E} {r : ℝ} {q : ℝ≥0} (hr : 0 < r) (hq : q < 1)
    (h : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      ‖(x - A (f x)) - (y - A (f y))‖ ≤ q * ‖x - y‖) :
    Function.Injective A :=
  A.injective_iff_surjective.mpr (surjective_of_return_secants A f hr hq h)

/-- A square finite-dimensional zero problem certified with pairwise secants
and a strict centre margin. The pairwise estimate also detects raw zeros. -/
theorem exists_zero_of_return_secants [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (f : E → E) {c : E} {r : ℝ} {q : ℝ≥0}
    (hq : q < 1) (hmargin : ‖A (f c)‖ + (q : ℝ) * r < r)
    (h : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      ‖(x - A (f x)) - (y - A (f y))‖ ≤ q * ‖x - y‖) :
    ∃ x ∈ ball c r, f x = 0 ∧ ∀ y ∈ closedBall c r, f y = 0 → y = x := by
  let T (x : E) := x - A (f x)
  have hqr : (q : ℝ) < 1 := hq
  have hr : 0 < r := by
    by_contra! hn
    linarith [mul_le_mul_of_nonpos_right hqr.le hn, norm_nonneg (A (f c))]
  have hLip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      dist (T x) (T y) ≤ q * dist x y := by
    simpa only [T, dist_eq_norm] using h
  have hcdisp : dist (T c) c ≤ ‖A (f c)‖ := by
    simp only [T, dist_eq_norm, sub_sub_cancel_left, norm_neg, le_refl]
  have hA := injective_of_return_secants A f hr hq h
  have hzero : ∀ x, T x = x ↔ f x = 0 := fun x => by
    simp only [T, sub_eq_self, map_eq_zero_iff A hA]
  obtain ⟨x, hx, hraw, hu⟩ := exists_solution_of_ball_contraction hr.le q.coe_nonneg
    hcdisp hmargin.le hLip hqr (fun x _ => (hzero x).mp) (fun x _ => (hzero x).mpr)
  exact ⟨x, mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hmargin), hraw, hu⟩

end RadiiPolynomial
