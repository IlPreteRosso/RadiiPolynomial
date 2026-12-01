import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs512 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-pieces/head-512.b64"))

theorem headBlock512 : checkedShard 512 16 inputs512 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
