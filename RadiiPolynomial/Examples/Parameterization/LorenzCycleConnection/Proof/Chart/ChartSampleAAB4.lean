import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB4 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-4.b64")]).getD #[])

def boundsAAB4 : ℚ × ℚ := assembledBound .aab 4 matrixAAB4

theorem checkedAAB4 :
    boundsAAB4.1 < 1 ∧ boundsAAB4.2 ≤ 72132581/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
