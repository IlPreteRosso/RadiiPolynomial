import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormSums

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section

private theorem combine (x y : ℝ) (m d : Nat) (q : ℚ)
    (h₁ : x ≤ (m:ℝ)/(d:ℝ)) (h₂ : y ≤ (q:ℝ)) :
    x+y ≤ (((m:ℚ)/(d:ℚ)+q : ℚ):ℝ) := by
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact add_le_add h₁ h₂

theorem ResidualData.cost_le (d : ResidualData) : d.cost ≤ (d.bound:ℝ) :=
  combine _ _ _ _ _ (headCost_le d.cols d.rhs) (tailCost_le d.center d.rows d.frequency_pos)

theorem physicalCost_le_computed (o : Label) : physicalCost o ≤ (computedY o:ℝ) :=
  ResidualData.cost_le (dataFor o)

theorem actual_cycle_floquet_Y (o : Label) : physicalCost o ≤ (yCap o:ℝ) :=
  le_trans (physicalCost_le_computed o) (Rat.cast_le.mpr (both_residual_checks o))

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
