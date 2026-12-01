import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB3 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-3.b64")]).getD #[])

def boundsAB3 : ℚ × ℚ := assembledBound .ab 3 matrixAB3

theorem checkedAB3 :
    boundsAB3.1 < 1 ∧ boundsAB3.2 ≤ 439199281/100000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
