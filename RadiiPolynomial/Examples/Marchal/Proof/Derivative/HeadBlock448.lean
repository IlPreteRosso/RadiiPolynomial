import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs448 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-448.b64"))

theorem headBlock448 : checkedShard 448 16 inputs448 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
