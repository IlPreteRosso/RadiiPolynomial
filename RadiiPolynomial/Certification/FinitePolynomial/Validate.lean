import RadiiPolynomial.Certification.FinitePolynomial.Interval
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Derivative
import RadiiPolynomial.Applications.FiniteDimensional.NewtonData
import RadiiPolynomial.Core.FiniteSecant
import RadiiPolynomial.Operators.Matrix.SupNorm

/-!
# Uniform roots for real polynomial systems with an interval right-hand side

The equation is `P(x) = b` for an exact real vector `b`. The interval description
of `b` and the rational validation choices can vary independently. The checker
computes a centre displacement bound and a full regional contraction bound.
It encloses the signed entries of `I - A DP` before taking their magnitudes.

`exists_solution` is the main entry point. Supply the polynomial syntax, an
enclosure for the right-hand sides, and the centre, return matrix and radius.
Decide `Checks` using rational arithmetic. The theorem then gives an open-ball
solution and uniqueness among solutions in the corresponding closed ball,
uniformly for each exact right-hand side in the box.
-/

open Metric LeanCert.Core MvPolyBridge MvPolyBridge.CompPoly
open scoped NNReal

namespace RadiiPolynomial.Certification.FinitePolynomial

/-- The return matrix, centre and positive radius chosen for validation.
The norm on `Fin n → ℝ` is the supremum norm. -/
structure Validation (n : ℕ) extends FiniteNewton n where
  radius : ℚ
  radius_pos : 0 < radius

namespace Validation

variable {n : ℕ} (v : Validation n)

/-- The centre of the real validation ball. -/
noncomputable def centerR : Fin n → ℝ := fun i => v.center i

/-- The exact real linear return with the given rational matrix. -/
noncomputable def returnMap : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  matCLM (v.inverse.map fun q => (q : ℝ))

/-- Coordinate intervals of the closed validation ball. -/
def region : Box n := fun i =>
  ⟨v.center i - v.radius, v.center i + v.radius, by linarith [v.radius_pos]⟩

theorem region_contains {x : Fin n → ℝ}
    (hx : x ∈ closedBall v.centerR (v.radius : ℝ)) : v.region.Contains x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  intro i
  have hi := (norm_le_pi_norm (x - v.centerR) i).trans hx
  simp only [Pi.sub_apply, centerR, Real.norm_eq_abs, abs_le] at hi
  simp only [region, IntervalRat.mem_def, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hi.1, hi.2]

/-- A signed interval for the centre row of `A (P(c) - b)`.
The polynomial at the rational centre is evaluated exactly. -/
def displacement (P : Fin n → CompPoly n) (rhs : Box n) (i : Fin n) : IntervalRat :=
  sumIntervals fun j =>
    ((IntervalRat.singleton (evalQ (P j) v.center)).sub (rhs j)).scale (v.inverse i j)

/-- Signed interval for entry `(i,k)` of `I - A DP(x)` across the validation region. -/
def defect (P : Fin n → CompPoly n) (i k : Fin n) : IntervalRat :=
  (IntervalRat.singleton (if i = k then 1 else 0)).sub
    (sumIntervals fun j => (evalInterval v.region ((P j).pderiv k)).scale (v.inverse i j))

/-- Maximum magnitude of the enclosure of the centre displacement. -/
def Y (P : Fin n → CompPoly n) (rhs : Box n) : ℚ :=
  FiniteNewton.rowMax fun i => absCap (v.displacement P rhs i)

/-- Maximum row sum of absolute caps of the signed defect intervals. -/
def Z (P : Fin n → CompPoly n) : ℚ :=
  FiniteNewton.rowMax fun i => ∑ k, absCap (v.defect P i k)

/-- The strict inward margin. Nonnegativity of the computed bounds and
positivity of the radius imply strict contraction from this check. -/
def Checks (P : Fin n → CompPoly n) (rhs : Box n) : Prop :=
  v.Y P rhs + v.Z P * v.radius < v.radius

instance (P : Fin n → CompPoly n) (rhs : Box n) : Decidable (v.Checks P rhs) :=
  inferInstanceAs (Decidable (_ < _))

/-- Soundness of `Y` for each exact right-hand side in the box. -/
theorem norm_displacement_le (P : Fin n → CompPoly n) {rhs : Box n}
    {b : Fin n → ℝ} (hb : rhs.Contains b) :
    ‖v.returnMap (fun j => (P j).evalBanach v.centerR - b j)‖ ≤ (v.Y P rhs : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast FiniteNewton.rowMax_nonneg _)]
  intro i
  rw [returnMap, matCLM_apply]
  refine (norm_le_absCap (I := v.displacement P rhs i) ?_).trans ?_
  · apply mem_sumIntervals
    intro j
    have hj : (P j).evalBanach v.centerR = (evalQ (P j) v.center : ℝ) := by
      change (P j).evalBanach (fun i => (v.center i : ℝ)) = _
      simpa [ratMap] using (evalBanach_ratMap (R := ℝ) (P j) v.center)
    change (v.inverse.map (fun q => (q : ℝ)) i j) *
      ((P j).evalBanach v.centerR - b j) ∈ _
    rw [Matrix.map_apply, hj]
    exact IntervalRat.mem_scale _ (IntervalRat.mem_sub (IntervalRat.mem_singleton _) (hb j))
  · exact_mod_cast FiniteNewton.le_rowMax (fun i => absCap (v.displacement P rhs i)) i

/-- The signed defect calculation encloses the actual matrix entry at each point of the ball. -/
theorem mem_defect (P : Fin n → CompPoly n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall v.centerR (v.radius : ℝ)) (i k : Fin n) :
    (1 - v.inverse.map (fun q => (q : ℝ)) * jacobian P x) i k ∈ v.defect P i k := by
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, defect]
  apply IntervalRat.mem_sub
  · by_cases h : i = k
    · simpa [h] using IntervalRat.mem_singleton 1
    · simpa [h] using IntervalRat.mem_singleton 0
  · apply mem_sumIntervals
    intro j
    change (v.inverse.map (fun q => (q : ℝ)) i j) * (jacobian P x j k) ∈ _
    rw [Matrix.map_apply, jacobian, Matrix.of_apply]
    exact IntervalRat.mem_scale _ (mem_evalInterval (v.region_contains hx) _)

/-- Soundness of the full regional derivative defect bound. -/
theorem norm_defect_le (P : Fin n → CompPoly n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall v.centerR (v.radius : ℝ)) :
    ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) - v.returnMap.comp (jacCLM P x)‖ ≤ (v.Z P : ℝ) := by
  apply opNorm_le_of_rowSum _ _ (id_sub_matCLM_comp_apply (jacCLM_apply P x) _)
    (by exact_mod_cast FiniteNewton.rowMax_nonneg _)
  intro i
  refine (Finset.sum_le_sum fun k _ => norm_le_absCap (v.mem_defect P hx i k)).trans ?_
  exact_mod_cast FiniteNewton.le_rowMax (fun i => ∑ k, absCap (v.defect P i k)) i

/-- The interval checker produces a pairwise contraction estimate on the actual step.
This estimate holds independently of which right-hand side is chosen. -/
theorem norm_step_sub_le (P : Fin n → CompPoly n) (b : Fin n → ℝ)
    {x y : Fin n → ℝ} (hx : x ∈ closedBall v.centerR (v.radius : ℝ))
    (hy : y ∈ closedBall v.centerR (v.radius : ℝ)) :
    ‖(x - v.returnMap (fun j => (P j).evalBanach x - b j)) -
      (y - v.returnMap (fun j => (P j).evalBanach y - b j))‖ ≤
        (v.Z P : ℝ) * ‖x - y‖ := by
  let F (u : Fin n → ℝ) : Fin n → ℝ := fun j => (P j).evalBanach u
  change ‖(x - v.returnMap (F x - b)) - (y - v.returnMap (F y - b))‖ ≤ _
  have hd (u : Fin n → ℝ) :
      HasFDerivAt (fun t => t - v.returnMap (F t - b))
        (ContinuousLinearMap.id ℝ (Fin n → ℝ) - v.returnMap.comp (jacCLM P u)) u :=
    (hasFDerivAt_id u).sub
      (v.returnMap.hasFDerivAt.comp u ((hasFDerivAt_system P u).sub_const b))
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (hd u).hasFDerivWithinAt) (fun _ hu => v.norm_defect_le P hu) hy hx

/-- A strict rational check certifies the actual polynomial equation for every exact
right-hand side described by the box. Uniqueness is local to the stated closed ball. -/
theorem exists_solution (P : Fin n → CompPoly n) {rhs : Box n} (hc : v.Checks P rhs)
    {b : Fin n → ℝ} (hb : rhs.Contains b) :
    ∃ x ∈ ball v.centerR (v.radius : ℝ), (∀ j, (P j).evalBanach x = b j) ∧
      ∀ y ∈ closedBall v.centerR (v.radius : ℝ), (∀ j, (P j).evalBanach y = b j) → y = x := by
  let q : ℝ≥0 := ⟨(v.Z P : ℝ), by exact_mod_cast FiniteNewton.rowMax_nonneg _⟩
  have hr : (0 : ℝ) < v.radius := by exact_mod_cast v.radius_pos
  have hY0 : (0 : ℝ) ≤ v.Y P rhs := by exact_mod_cast FiniteNewton.rowMax_nonneg _
  have hmargin : (v.Y P rhs : ℝ) + (v.Z P : ℝ) * (v.radius : ℝ) < (v.radius : ℝ) := by
    exact_mod_cast hc
  have hq : q < 1 := by
    change (v.Z P : ℝ) < 1
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have hm : ‖v.returnMap (fun j => (P j).evalBanach v.centerR - b j)‖ +
        (q : ℝ) * (v.radius : ℝ) < (v.radius : ℝ) :=
    (add_le_add (v.norm_displacement_le P hb) le_rfl).trans_lt hmargin
  obtain ⟨x, hx, h0, hu⟩ := exists_zero_of_return_secants
    v.returnMap.toLinearMap (fun u j => (P j).evalBanach u - b j) hq hm
    (fun _ hx _ hy => v.norm_step_sub_le P b hx hy)
  refine ⟨x, hx, fun j => sub_eq_zero.mp (congrFun h0 j), ?_⟩
  intro y hy hyEq
  exact hu y hy (funext fun j => sub_eq_zero.mpr (hyEq j))

end Validation

end RadiiPolynomial.Certification.FinitePolynomial
