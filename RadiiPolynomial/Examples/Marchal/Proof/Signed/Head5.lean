import RadiiPolynomial.Examples.Marchal.Proof.Archive.Head
import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque inverseInput5 : Array (ℤ×ℤ) := ((RadiiPolynomial.Examples.Marchal.Internal.Archive.inversePairs (32*activeRows*21) (include_str "../../data/inverse-5.b64")).getD #[]).map (fun z => (Int.shiftLeft z.1 28, Int.shiftLeft z.2 28))
opaque outputTable5 : Array (ℤ×ℤ) := RadiiPolynomial.Examples.Marchal.Internal.Archive.headRows inverseInput5 32

theorem headCheck5 :
    ∀ i : Fin 32, headRowCheck inverseInput5 outputTable5 i.val := by
  native_decide

theorem headArith5 :
    headGroupNumerator 160 32 outputTable5 * 10^15 ≤
      137195 * (commonDenom*scaleNat*headWeightDenom) := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
