import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB24 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-24.b64")]).getD #[])

def boundsAB24 : ℚ × ℚ := assembledBound .ab 24 matrixAB24

theorem checkedAB24 :
    boundsAB24.1 < 1 ∧ boundsAB24.2 ≤ 114483691/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
