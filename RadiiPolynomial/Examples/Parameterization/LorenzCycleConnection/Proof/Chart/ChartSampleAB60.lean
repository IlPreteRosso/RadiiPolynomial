import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def matrixAB60 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-60.b64")]).getD #[])

def boundsAB60 : ℚ × ℚ := assembledBound .ab 60 matrixAB60

theorem checkedAB60 :
    boundsAB60.1 < 1 ∧ boundsAB60.2 ≤ 15305511/500000000 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
