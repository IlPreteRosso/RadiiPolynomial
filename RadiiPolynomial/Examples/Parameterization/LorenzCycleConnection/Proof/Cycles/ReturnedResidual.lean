import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnDetection

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleResidualNorm

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale massGrid inverseDen residualDen allRows headRows chunks center gauges applyNumerator

def tailSlot (i : Fin 2406) : Slot :=
  .mode ⟨i.val/1203, by omega⟩ ⟨i.val%3,Nat.mod_lt _ (by decide)⟩ (((i.val/3%401:Nat):Int)-200)

def returnedHeadTerm (d : ResidualData) (i : Fin dim) : State :=
  lpOneAlg.single (slotOf i) (matrixRow d.cols d.rhs i.val)

def returnedTailTerm (d : ResidualData) (i : Fin 2406) : State :=
  let k := ((i.val/3%401:Nat):Int)-200
  if 100<k.natAbs then lpOneAlg.single (tailSlot i)
    ((coord d.rows i.val:ℂ)/(residualDen:ℂ)/tailSymbol d.center (i.val/1203) k)
  else 0

def ResidualData.returned (d : ResidualData) : State :=
  (∑ i, returnedHeadTerm d i) + ∑ i, returnedTailTerm d i

private theorem head_term_norm (d : ResidualData) (i : Fin dim) :
    ‖returnedHeadTerm d i‖ = nu (headK i.val)*‖matrixRow d.cols d.rhs i.val‖ := by
  rw [returnedHeadTerm,lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,w_slot,mul_comm]

private theorem tail_term_norm (d : ResidualData) (i : Fin 2406) :
    ‖returnedTailTerm d i‖ = tailTerm d.center d.rows i := by
  unfold returnedTailTerm tailTerm
  dsimp only
  split_ifs
  · rw [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,mul_comm]
    rfl
  · exact norm_zero

private theorem sum_norm {X : Type*} [SeminormedAddCommGroup X] {ι : Type*} [Fintype ι]
    (f : ι → X) (g : ι → ℝ) (h : ∀ i, ‖f i‖ = g i) : ‖∑ i, f i‖ ≤ ∑ i, g i :=
  (norm_sum_le Finset.univ f).trans_eq (Finset.sum_congr rfl (fun i _ => h i))

attribute [local irreducible] returnedTailTerm returnedHeadTerm tailTerm matrixRow nu headK

private theorem headPart (d : ResidualData) :
    ‖∑ i, returnedHeadTerm d i‖ ≤ headCost d.cols d.rhs :=
  sum_norm (X:=State) (ι:=Fin dim) (returnedHeadTerm d)
    (fun i => nu (headK i.val)*‖matrixRow d.cols d.rhs i.val‖) (head_term_norm d)

attribute [local irreducible] Finset.univ Finset.sum

set_option maxRecDepth 16384 in
private theorem tailPart (d : ResidualData) :
    ‖∑ i : Fin 2406, returnedTailTerm d i‖ ≤ ∑ i : Fin 2406, tailTerm d.center d.rows i :=
  sum_norm (X:=State) (ι:=Fin 2406) (returnedTailTerm d)
    (tailTerm d.center d.rows) (tail_term_norm d)

theorem residualVector_norm (d : ResidualData) : ‖d.returned‖ ≤ d.cost := by
  exact le_trans (norm_add_le (∑ i : Fin dim, returnedHeadTerm d i)
      (∑ j : Fin 2406, returnedTailTerm d j)) (add_le_add (headPart d) (tailPart d))

theorem actual_displacement_norm (o : Label) : ‖(dataFor o).returned‖ ≤ (yCap o:ℝ) :=
  (residualVector_norm _).trans (actual_cycle_floquet_Y o)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
