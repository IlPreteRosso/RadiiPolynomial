import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB6 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-6.b64")]).getD #[])

def boundsAAB6 : ℚ × ℚ := assembledBound .aab 6 matrixAAB6

theorem checkedAAB6 :
    boundsAAB6.1 < 1 ∧ boundsAAB6.2 ≤ 22217/625000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
