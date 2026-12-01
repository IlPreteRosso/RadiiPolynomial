import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs288 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-9.b64"))

theorem headBlock288 : checkedShard 288 32 inputs288 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
