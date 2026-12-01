import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs480 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-480.b64"))

theorem headBlock480 : checkedShard 480 16 inputs480 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
