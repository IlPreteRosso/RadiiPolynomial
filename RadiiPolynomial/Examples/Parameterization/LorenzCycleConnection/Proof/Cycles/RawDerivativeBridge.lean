import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleBridge

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section
attribute [local irreducible] dim

theorem actual_returned_derivative (o : Label) : (fullReturn o).comp (rawJac o) = correctionLinear o := by
  rw [correctionLinear, defect, sub_sub_cancel]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
