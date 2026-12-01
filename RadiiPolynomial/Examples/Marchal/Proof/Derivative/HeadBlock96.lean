import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def inputs96 := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-3.b64"))

theorem headBlock96 : checkedShard 96 32 inputs96 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
