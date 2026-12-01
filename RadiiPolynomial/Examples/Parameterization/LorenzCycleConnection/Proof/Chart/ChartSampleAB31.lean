import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB31 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-31.b64")]).getD #[])

def boundsAB31 : ℚ × ℚ := assembledBound .ab 31 matrixAB31

theorem checkedAB31 :
    boundsAB31.1 < 1 ∧ boundsAB31.2 ≤ 77104671/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
