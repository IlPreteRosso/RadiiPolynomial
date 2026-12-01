import RadiiPolynomial.Examples.Marchal.Proof.Archive.Head
import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque inverseInput1 : Array (ℤ×ℤ) := ((RadiiPolynomial.Examples.Marchal.Internal.Archive.inversePairs (32*activeRows*21) (include_str "../../data/inverse-1.b64")).getD #[]).map (fun z => (Int.shiftLeft z.1 28, Int.shiftLeft z.2 28))
opaque outputTable1 : Array (ℤ×ℤ) := RadiiPolynomial.Examples.Marchal.Internal.Archive.headRows inverseInput1 32

theorem headCheck1 :
    ∀ i : Fin 32, headRowCheck inverseInput1 outputTable1 i.val := by
  native_decide

theorem headArith1 :
    headGroupNumerator 32 32 outputTable1 * 10^15 ≤
      741566 * (commonDenom*scaleNat*headWeightDenom) := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
