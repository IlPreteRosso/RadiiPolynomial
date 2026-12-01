import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB12 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-12.b64")]).getD #[])

def boundsAB12 : ℚ × ℚ := assembledBound .ab 12 matrixAB12

theorem checkedAB12 :
    boundsAB12.1 < 1 ∧ boundsAB12.2 ≤ 409155903/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
