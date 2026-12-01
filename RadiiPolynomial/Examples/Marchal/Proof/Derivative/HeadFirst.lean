import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGridProof

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def firstNearTable := (RadiiPolynomial.Examples.Marchal.Internal.Archive.shardText (include_str "../../data/replay/derivative/near-input/head-0.b64"))

theorem firstNear : checkedShard 0 32 firstNearTable = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
