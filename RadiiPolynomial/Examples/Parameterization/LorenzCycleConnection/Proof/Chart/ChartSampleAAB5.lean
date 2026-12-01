import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB5 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-5.b64")]).getD #[])

def boundsAAB5 : ℚ × ℚ := assembledBound .aab 5 matrixAAB5

theorem checkedAAB5 :
    boundsAAB5.1 < 1 ∧ boundsAAB5.2 ≤ 48329979/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
