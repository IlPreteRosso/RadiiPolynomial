import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs192 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-6.b64"))

theorem headBlock192 : checkedShard 192 32 inputs192 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
