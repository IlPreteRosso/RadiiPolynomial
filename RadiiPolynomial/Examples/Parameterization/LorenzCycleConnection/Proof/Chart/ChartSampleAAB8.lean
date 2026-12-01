import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB8 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-8.b64")]).getD #[])

def boundsAAB8 : ℚ × ℚ := assembledBound .aab 8 matrixAAB8

theorem checkedAAB8 :
    boundsAAB8.1 < 1 ∧ boundsAAB8.2 ≤ 22584603/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
