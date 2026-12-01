import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB15 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-15.b64")]).getD #[])

def boundsAB15 : ℚ × ℚ := assembledBound .ab 15 matrixAB15

theorem checkedAB15 :
    boundsAB15.1 < 1 ∧ boundsAB15.2 ≤ 132004663/500000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
