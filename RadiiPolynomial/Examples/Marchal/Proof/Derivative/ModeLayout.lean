import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual

theorem nearSinePositive :
    ∀ q : Fin nearColumnCount, isSine (nearLayout[q.val]!).1=true → 0<(nearLayout[q.val]!).2 := by
  native_decide

theorem nearEvolutionary :
    ∀ q : Fin nearColumnCount, 70<(nearLayout[q.val]!).2.natAbs → 3 ≤ (nearLayout[q.val]!).1.val := by
  native_decide

theorem nearInHead :
    ∀ q : Fin nearColumnCount, (nearLayout[q.val]!).2.natAbs ≤ 70 →
      ∃ i : Fin activeRows, headRow i=nearLayout[q.val]! := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
