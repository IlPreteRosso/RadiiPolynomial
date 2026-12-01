import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB17 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-17.b64")]).getD #[])

def boundsAB17 : ℚ × ℚ := assembledBound .ab 17 matrixAB17

theorem checkedAB17 :
    boundsAB17.1 < 1 ∧ boundsAB17.2 ≤ 20879411/100000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
