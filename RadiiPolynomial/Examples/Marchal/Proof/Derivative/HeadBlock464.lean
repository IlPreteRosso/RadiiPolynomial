import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs464 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-464.b64"))

theorem headBlock464 : checkedShard 464 16 inputs464 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
