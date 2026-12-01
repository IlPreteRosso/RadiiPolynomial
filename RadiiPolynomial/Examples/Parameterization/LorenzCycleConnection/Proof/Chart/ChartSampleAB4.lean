import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB4 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-4.b64")]).getD #[])

def boundsAB4 : ℚ × ℚ := assembledBound .ab 4 matrixAB4

theorem checkedAB4 :
    boundsAB4.1 < 1 ∧ boundsAB4.2 ≤ 2976942989/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
