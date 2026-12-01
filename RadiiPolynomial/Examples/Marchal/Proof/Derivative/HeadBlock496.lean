import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs496 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-496.b64"))

theorem headBlock496 : checkedShard 496 16 inputs496 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
