import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleJacobian

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
/-- First block of the complete finite derivative defect test on both actual inputs. -/
theorem defect_block_00 (o : Label) : rawDefectCheck o 0 64 = true := by
  cases o <;> native_decide
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
