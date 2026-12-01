import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB14 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-14.b64")]).getD #[])

def boundsAB14 : ℚ × ℚ := assembledBound .ab 14 matrixAB14

theorem checkedAB14 :
    boundsAB14.1 < 1 ∧ boundsAB14.2 ≤ 3769733/12500000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
