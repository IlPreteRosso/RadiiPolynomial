import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAAB2 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AAB-2.b64")]).getD #[])

def boundsAAB2 : ℚ × ℚ := assembledBound .aab 2 matrixAAB2

theorem checkedAAB2 :
    boundsAAB2.1 < 1 ∧ boundsAAB2.2 ≤ 325293827/1000000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
