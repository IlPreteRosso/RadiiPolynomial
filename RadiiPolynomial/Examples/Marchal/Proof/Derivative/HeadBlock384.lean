import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs384 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-12.b64"))

theorem headBlock384 : checkedShard 384 32 inputs384 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
