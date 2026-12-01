import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB7 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-7.b64")]).getD #[])

def boundsAAB7 : ℚ × ℚ := assembledBound .aab 7 matrixAAB7

theorem checkedAAB7 :
    boundsAAB7.1 < 1 ∧ boundsAAB7.2 ≤ 27754867/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
