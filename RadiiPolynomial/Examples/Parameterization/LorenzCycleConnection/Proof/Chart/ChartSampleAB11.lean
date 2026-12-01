import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB11 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-11.b64")]).getD #[])

def boundsAB11 : ℚ × ℚ := assembledBound .ab 11 matrixAB11

theorem checkedAB11 :
    boundsAB11.1 < 1 ∧ boundsAB11.2 ≤ 487593489/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
