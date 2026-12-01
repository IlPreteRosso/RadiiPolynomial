import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs432 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-432.b64"))

theorem headBlock432 : checkedShard 432 16 inputs432 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
