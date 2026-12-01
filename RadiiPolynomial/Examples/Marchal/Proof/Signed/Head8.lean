import RadiiPolynomial.Examples.Marchal.Proof.Archive.Head
import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque inverseInput8 : Array (ℤ×ℤ) := ((RadiiPolynomial.Examples.Marchal.Internal.Archive.inversePairs (30*activeRows*21) (include_str "../../data/inverse-8.b64")).getD #[]).map (fun z => (Int.shiftLeft z.1 28, Int.shiftLeft z.2 28))
opaque outputTable8 : Array (ℤ×ℤ) := RadiiPolynomial.Examples.Marchal.Internal.Archive.headRows inverseInput8 30

theorem headCheck8 :
    ∀ i : Fin 30, headRowCheck inverseInput8 outputTable8 i.val := by
  native_decide

theorem headArith8 :
    headGroupNumerator 256 30 outputTable8 * 10^15 ≤
      10857 * (commonDenom*scaleNat*headWeightDenom) := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
