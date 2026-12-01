import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs560 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-560.b64"))

theorem headBlock560 : checkedShard 560 6 inputs560 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
