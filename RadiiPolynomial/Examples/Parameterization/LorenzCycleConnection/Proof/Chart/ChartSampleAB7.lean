import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB7 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-7.b64")]).getD #[])

def boundsAB7 : ℚ × ℚ := assembledBound .ab 7 matrixAB7

theorem checkedAB7 :
    boundsAB7.1 < 1 ∧ boundsAB7.2 ≤ 238162423/200000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
