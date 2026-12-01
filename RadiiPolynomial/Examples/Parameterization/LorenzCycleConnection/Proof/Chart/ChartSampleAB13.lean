import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB13 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-13.b64")]).getD #[])

def boundsAB13 : ℚ × ℚ := assembledBound .ab 13 matrixAB13

theorem checkedAB13 :
    boundsAB13.1 < 1 ∧ boundsAB13.2 ≤ 348807911/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
