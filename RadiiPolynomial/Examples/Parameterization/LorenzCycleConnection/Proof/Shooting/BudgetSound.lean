import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingBudget

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.WeightedShooting

/-! Turn finite interval budgets into actual bounds on the decoded step. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric Finset

theorem guardInterval_contains {I : QInterval} {x y : ℝ} {ε : ℚ}
    (hx : I.Contains x) (hxy : |y-x| ≤ (ε:ℝ)) : (guardInterval I ε).Contains y := by
  simp only [guardInterval,QInterval.Contains,Rat.cast_sub,Rat.cast_add]
  exact ⟨by linarith [hx.1,(abs_le.mp hxy).1],by linarith [hx.2,(abs_le.mp hxy).2]⟩

theorem rounded_contains {I : QInterval} {x : ℝ} (hx : I.Contains x) :
    (rounded I).Contains x := by
  have hS : 0<digitScale := by norm_num [digitScale]
  have h₁ : ((⌊I.lo*digitScale⌋:ℤ):ℚ)/digitScale ≤ I.lo :=
    (div_le_iff₀ hS).mpr (Int.floor_le _)
  have h₂ : I.hi ≤ ((⌈I.hi*digitScale⌉:ℤ):ℚ)/digitScale :=
    (le_div_iff₀ hS).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr h₁).trans hx.1,hx.2.trans (Rat.cast_le.mpr h₂)⟩

theorem matrixQ_face (v : Coordinates) (i : Index) :
    archivedPreconditioner v i = ∑ j : Index, (matrixQ i j:ℝ) * v j := by
  simp only [archivedPreconditioner,matrixOperator_apply,Matrix.mulVec,dotProduct,
    decodedMatrix,matrixQ,Rat.cast_div,Rat.cast_intCast]

/-- Soundness of the finite displacement calculation. -/
theorem Y_bound_of_center_enclosures (F : Coordinates → Coordinates)
    (hrow : ∀ i : Index, (centerValues[i.val]!).Contains (F normalCenter i)) :
    ‖returnResidual F normalCenter‖ ≤ 3/500000 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have H := intervalSum_contains (u:=fun k : Index =>
      QInterval.mul (QInterval.point (matrixQ i k)) centerValues[k.val]!)
    (v:=fun k => (matrixQ i k:ℝ)*F normalCenter k)
    (fun k => QInterval.mul_contains (QInterval.point_contains _) (hrow k))
  have hY := QInterval.abs_le_mag H
  have hi : (preconditionedRowMass centerValues i : ℝ) ≤ ((3/500000:ℚ):ℝ) :=
    Rat.cast_le.mpr (finite_weighted_Y i)
  rw [returnResidual,Real.norm_eq_abs,abs_div,abs_of_pos (rowWeight_pos i),matrixQ_face]
  apply (div_le_div_of_nonneg_right hY (rowWeight_pos i).le).trans
  simpa only [preconditionedRowMass,Rat.cast_div,Rat.cast_ofNat] using hi

/-- A real coefficient attached to each entry of a sparse interval column. -/
def EntryMatches (x : Index×QInterval) (y : Index×ℝ) : Prop :=
  x.1=y.1 ∧ x.2.Contains y.2

def sparseColumnValue (c : List (Index×ℝ)) (i : Index) : ℝ :=
  (c.map (fun (k,x) => (matrixQ i k:ℝ)*x)).sum

private theorem sumBoxes_contains {u : List QInterval} {v : List ℝ}
    (h : List.Forall₂ QInterval.Contains u v) : (sumBoxes u).Contains v.sum := by
  induction h with
  | nil => simpa only [sumBoxes,List.foldr_nil,List.sum_nil,Rat.cast_zero] using QInterval.point_contains 0
  | cons h _ ih =>
    simpa only [sumBoxes,List.foldr_cons,List.sum_cons] using QInterval.add_contains h ih

theorem preconditionedColumn_contains (i : Index) {u : List (Index×QInterval)}
    {v : List (Index×ℝ)} (h : List.Forall₂ EntryMatches u v) :
    (sumBoxes (u.map (fun (k,e) => QInterval.mul (QInterval.point (matrixQ i k)) e))).Contains
      (sparseColumnValue v i) := by
  apply sumBoxes_contains
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih =>
    simp only [List.map_cons]
    exact List.Forall₂.cons
      (by obtain ⟨he,hv⟩ := h
          rw [he]
          exact QInterval.mul_contains (QInterval.point_contains _) hv) ih

def exactStepEntry (J : Index → List (Index×ℝ)) (i j : Index) : ℝ :=
  (if i=j then 1 else 0) - (rowWeight j / rowWeight i:ℚ) * sparseColumnValue (J j) i

theorem exactStep_row_bound {J : Index → List (Index×ℝ)}
    (hJ : ∀ j : Index, List.Forall₂ EntryMatches (enclosedColumns[j.val]!) (J j)) (i : Index) :
    (∑ j : Index, |exactStepEntry J i j|) ≤ 1/5 := by
  have hQ : (signedRowDefect enclosedColumns i:ℝ) ≤ ((1/5:ℚ):ℝ) :=
    Rat.cast_le.mpr (finite_weighted_Q i)
  have hi : (∑ j : Index, |exactStepEntry J i j|) ≤ (signedRowDefect enclosedColumns i:ℝ) := by
    rw [signedRowDefect,Rat.cast_sum]
    refine sum_le_sum fun j _ => ?_
    have h := QInterval.abs_le_mag (QInterval.sub_contains (QInterval.point_contains (if i=j then 1 else 0))
      (QInterval.mul_contains (QInterval.point_contains (rowWeight j/rowWeight i))
        (preconditionedColumn_contains i (hJ j))))
    by_cases hj : i=j <;> simpa only [exactStepEntry,hj,ite_true,ite_false,Rat.cast_zero,Rat.cast_one] using h
  exact hi.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hQ)

theorem contraction_of_secant_enclosures (F : Coordinates → Coordinates)
    (h : ∀ x ∈ closedBall normalCenter shootingRadius, ∀ y ∈ closedBall normalCenter shootingRadius,
      ∃ J : Index → List (Index×ℝ),
        (∀ j : Index, List.Forall₂ EntryMatches (enclosedColumns[j.val]!) (J j)) ∧
        (∀ i : Index, step F x i-step F y i =
          ∑ j : Index, exactStepEntry J i j*(x j-y j))) :
    ∀ x ∈ closedBall normalCenter shootingRadius, ∀ y ∈ closedBall normalCenter shootingRadius,
      ‖step F x-step F y‖ ≤ (1/5:ℝ)*‖x-y‖ := by
  intro x hx y hy
  obtain ⟨J,hJ,hxy⟩ := h x hx y hy
  have hD : ∀ i : Index, |x i-y i| ≤ ‖x-y‖ := fun i => by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,hxy]
  calc
    _ ≤ ∑ j, |exactStepEntry J i j*(x j-y j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |exactStepEntry J i j| * ‖x-y‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hD j) (abs_nonneg _)
    _ = (∑ j, |exactStepEntry J i j|)*‖x-y‖ := (Finset.sum_mul ..).symm
    _ ≤ (1/5:ℝ)*‖x-y‖ := mul_le_mul_of_nonneg_right (exactStep_row_bound hJ i) (norm_nonneg _)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
