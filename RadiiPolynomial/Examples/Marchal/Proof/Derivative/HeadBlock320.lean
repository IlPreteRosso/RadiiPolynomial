import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs320 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-10.b64"))

theorem headBlock320 : checkedShard 320 32 inputs320 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
