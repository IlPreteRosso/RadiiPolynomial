import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB20 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-20.b64")]).getD #[])

def boundsAB20 : ℚ × ℚ := assembledBound .ab 20 matrixAB20

theorem checkedAB20 :
    boundsAB20.1 < 1 ∧ boundsAB20.2 ≤ 78025483/500000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
