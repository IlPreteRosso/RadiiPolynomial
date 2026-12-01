import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB10 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-10.b64")]).getD #[])

def boundsAB10 : ℚ × ℚ := assembledBound .ab 10 matrixAB10

theorem checkedAB10 :
    boundsAB10.1 < 1 ∧ boundsAB10.2 ≤ 59135863/100000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
