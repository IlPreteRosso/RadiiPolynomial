import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB3 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-3.b64")]).getD #[])

def boundsAAB3 : ℚ × ℚ := assembledBound .aab 3 matrixAAB3

theorem checkedAAB3 :
    boundsAAB3.1 < 1 ∧ boundsAAB3.2 ≤ 31733493/250000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
