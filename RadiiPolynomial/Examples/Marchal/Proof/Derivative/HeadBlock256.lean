import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs256 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-8.b64"))

theorem headBlock256 : checkedShard 256 32 inputs256 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
