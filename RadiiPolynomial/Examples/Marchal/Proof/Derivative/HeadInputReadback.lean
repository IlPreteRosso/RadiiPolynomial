import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ExactHeadRead
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactHeadTableRead

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem headNumerator_round_readback (s count : ℕ) (text : String)
    (hInput : inputWitnessCheck (groupsInWindow s count) s count text=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c)
    (i : Fin activeRows) (n : ℤ)
    (hn : n.natAbs ≤ 100) :
    (readShard s count text)[(c*activeRows+i.val)*101+n.natAbs]! =
      roundComplex (headNumerator q i n) derivativeDenom := by
  have he := inputWitness_at _ _ _ _ hInput hc i (show n.natAbs<101 by omega)
  rw [computedHeadEntry_window _ _ _ hc] at he
  rw [←he]
  unfold computedHeadEntry headNumerator
  rw [←hq]
  exact congrArg (fun z => roundComplex z derivativeDenom)
    (numerator_abs_parameter q (headRow i).1 (headRow i).2 n (layoutInHead i))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
