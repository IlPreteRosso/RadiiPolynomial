import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs64 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-2.b64"))

theorem headBlock64 : checkedShard 64 32 inputs64 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
