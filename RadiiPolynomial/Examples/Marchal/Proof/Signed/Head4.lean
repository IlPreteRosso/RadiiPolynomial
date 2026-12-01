import RadiiPolynomial.Examples.Marchal.Proof.Archive.Head
import RadiiPolynomial.Examples.Marchal.Proof.Archive.Dyadic
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque inverseInput4 : Array (ℤ×ℤ) := ((RadiiPolynomial.Examples.Marchal.Internal.Archive.inversePairs (32*activeRows*21) (include_str "../../data/inverse-4.b64")).getD #[]).map (fun z => (Int.shiftLeft z.1 28, Int.shiftLeft z.2 28))
opaque outputTable4 : Array (ℤ×ℤ) := RadiiPolynomial.Examples.Marchal.Internal.Archive.headRows inverseInput4 32

theorem headCheck4 :
    ∀ i : Fin 32, headRowCheck inverseInput4 outputTable4 i.val := by
  native_decide

theorem headArith4 :
    headGroupNumerator 128 32 outputTable4 * 10^15 ≤
      1851726 * (commonDenom*scaleNat*headWeightDenom) := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
