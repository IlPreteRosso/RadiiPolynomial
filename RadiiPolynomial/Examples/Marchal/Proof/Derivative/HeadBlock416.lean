import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs416 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-416.b64"))

theorem headBlock416 : checkedShard 416 16 inputs416 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
