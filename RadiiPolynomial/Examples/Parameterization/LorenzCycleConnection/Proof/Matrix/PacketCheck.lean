import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.SparseBounds

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

def packetColumns (dimension : Nat) (chunks : Array String) : Array (List Entry) :=
  (readChunks dimension chunks).getD #[]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
