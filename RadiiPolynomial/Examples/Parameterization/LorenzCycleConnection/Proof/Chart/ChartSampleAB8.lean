import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB8 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-8.b64")]).getD #[])

def boundsAB8 : ℚ × ℚ := assembledBound .ab 8 matrixAB8

theorem checkedAB8 :
    boundsAB8.1 < 1 ∧ boundsAB8.2 ≤ 230715791/250000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
