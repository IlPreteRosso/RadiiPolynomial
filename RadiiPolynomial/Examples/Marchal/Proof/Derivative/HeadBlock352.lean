import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs352 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-11.b64"))

theorem headBlock352 : checkedShard 352 32 inputs352 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
