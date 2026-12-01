import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB9 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-9.b64")]).getD #[])

def boundsAB9 : ℚ × ℚ := assembledBound .ab 9 matrixAB9

theorem checkedAB9 :
    boundsAB9.1 < 1 ∧ boundsAB9.2 ≤ 365563939/500000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
