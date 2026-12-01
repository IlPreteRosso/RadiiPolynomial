import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs528 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-528.b64"))

theorem headBlock528 : checkedShard 528 16 inputs528 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
