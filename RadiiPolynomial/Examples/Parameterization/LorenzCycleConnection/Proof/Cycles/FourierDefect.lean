import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ColumnBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnDetection

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
noncomputable section
attribute [local irreducible] dim

def projectAtom (p : Slot) : Head seriesWeight :=
  match indexOf p with
  | some j => lpOneAlg.single j 1
  | none => 0

private theorem project_cost (p : Slot) :
    ‖projectAtom p‖ ≤ 1 * FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight,one_mul]
  cases h : indexOf p with
  | none => simpa [projectAtom,h] using (w_pos p).le
  | some j =>
    rw [projectAtom,h,lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,norm_one,one_mul,
      ← slot_index h,w_slot]
    rfl

private theorem include_cost (i : Fin dim) :
    ‖(lpOneAlg.single (slotOf i) (1:ℂ) : State)‖ ≤
      1 * FiberTrivialization.weight (E:=WeightedScalar ℂ seriesWeight) i := by
  rw [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight,
    norm_one,one_mul,one_mul,w_slot]
  rfl

def projectHead : State →L[ℂ] Head seriesWeight := lpOneAlg.liftCLM projectAtom 1 project_cost
def includeHead : Head seriesWeight →L[ℂ] State :=
  lpOneAlg.liftCLM (fun i => lpOneAlg.single (slotOf i) 1) 1 include_cost

theorem projectHead_norm : ‖projectHead‖ ≤ 1 := lpOneAlg.norm_liftCLM_le _ _ zero_le_one
theorem includeHead_norm : ‖includeHead‖ ≤ 1 := lpOneAlg.norm_liftCLM_le _ _ zero_le_one

def finitePart (o : Label) : State →L[ℂ] State :=
  (includeHead.comp (ContinuousLinearMap.id ℂ _ -
    (matrixCLM seriesWeight seriesWeight (returnHead o)).comp
      (matrixCLM seriesWeight seriesWeight (derivativeHead o)))).comp projectHead

theorem finitePart_norm (o : Label) : ‖finitePart o‖ ≤ 1/1000 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
  calc
    _ ≤ (1 * (1/1000:ℝ)) * 1 := by
      apply mul_le_mul _ projectHead_norm (norm_nonneg _) (by norm_num)
      exact mul_le_mul includeHead_norm (finite_derivative_defect o) (norm_nonneg _) zero_le_one
    _ = _ := by ring

def offAtom (o : Label) : Slot → State
  | .mode n j k => offColumn o n j k
  | _ => 0

private theorem off_cost (o : Label) (p : Slot) :
    ‖offAtom o p‖ ≤ (nearThousand o:ℝ)/1000 * FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  cases p with
  | mode n j k => exact off_column_bound _ _ _ _
  | frequency | rate => simp only [offAtom,norm_zero,w,mul_one]; positivity

def offOperator (o : Label) : State →L[ℂ] State :=
  lpOneAlg.liftCLM (offAtom o) _ (off_cost o)

def defect (o : Label) : State →L[ℂ] State := finitePart o - offOperator o

theorem offOperator_norm (o : Label) : ‖offOperator o‖ ≤ (nearThousand o:ℝ)/1000 :=
  lpOneAlg.norm_liftCLM_le (offAtom o) (off_cost o) (by positivity)

attribute [local irreducible] finitePart offOperator

private theorem sub_cost {T : Type*} [SeminormedAddCommGroup T] (f g : T) (r : ℝ)
    (h₁ : ‖f‖ ≤ 1/1000) (h₂ : ‖g‖ ≤ r/1000) : ‖f-g‖ ≤ (1+r)/1000 :=
  (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

set_option maxRecDepth 8192 in
theorem defect_norm (o : Label) : ‖defect o‖ ≤ (1 + (nearThousand o:ℝ))/1000 :=
  sub_cost (finitePart o) (offOperator o) _ (finitePart_norm o) (offOperator_norm o)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
