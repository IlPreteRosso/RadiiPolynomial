import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs160 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-5.b64"))

theorem headBlock160 : checkedShard 160 32 inputs160 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
