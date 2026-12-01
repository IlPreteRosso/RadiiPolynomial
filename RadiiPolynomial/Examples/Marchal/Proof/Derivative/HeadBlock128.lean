import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs128 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-4.b64"))

theorem headBlock128 : checkedShard 128 32 inputs128 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
