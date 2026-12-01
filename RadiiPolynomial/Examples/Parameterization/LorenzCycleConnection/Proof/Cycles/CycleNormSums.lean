import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormLemmas

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale massGrid inverseDen residualDen allRows headRows chunks center gauges applyNumerator
theorem headCost_le (cols : Array (List Entry)) (rhs : Array GI) :
    headCost cols rhs ≤ ((returnedSum (applyNumerator cols rhs dim):Nat):ℝ)/
        ((massGrid*inverseDen*residualDen:Nat):ℝ) := by
  unfold headCost returnedSum
  apply generic_sum
  intro j
  rw [decoded_matrix_row]
  exact cap_head_entry _ _

theorem tailCost_le (v rows : Array GI) (hω : 0<frequency v) :
    (∑ i, tailTerm v rows i) ≤ (tailSum v rows:ℝ) := by
  unfold tailSum
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold tailTerm
  dsimp only
  split_ifs with h
  · simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
    exact cap_tail_entry _ _ _ _ hω (lt_trans (by decide : 0<100) h)
  · simp

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
