import RadiiPolynomial.Examples.Marchal.Proof.Archive.Head
import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque inverseInput6 : Array (ℤ×ℤ) := ((RadiiPolynomial.Examples.Marchal.Internal.Archive.inversePairs (32*activeRows*21) (include_str "../../data/inverse-6.b64")).getD #[]).map (fun z => (Int.shiftLeft z.1 28, Int.shiftLeft z.2 28))
opaque outputTable6 : Array (ℤ×ℤ) := RadiiPolynomial.Examples.Marchal.Internal.Archive.headRows inverseInput6 32

theorem headCheck6 :
    ∀ i : Fin 32, headRowCheck inverseInput6 outputTable6 i.val := by
  native_decide

theorem headArith6 :
    headGroupNumerator 192 32 outputTable6 * 10^15 ≤
      54 * (commonDenom*scaleNat*headWeightDenom) := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
