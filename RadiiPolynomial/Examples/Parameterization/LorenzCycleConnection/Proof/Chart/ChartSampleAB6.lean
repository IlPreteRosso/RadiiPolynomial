import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB6 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-6.b64")]).getD #[])

def boundsAB6 : ℚ × ℚ := assembledBound .ab 6 matrixAB6

theorem checkedAB6 :
    boundsAB6.1 < 1 ∧ boundsAB6.2 ≤ 1572715309/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
