import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs32 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-1.b64"))

theorem headBlock32 : checkedShard 32 32 inputs32 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
