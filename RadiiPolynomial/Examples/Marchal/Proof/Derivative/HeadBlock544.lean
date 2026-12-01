import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs544 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-544.b64"))

theorem headBlock544 : checkedShard 544 16 inputs544 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
