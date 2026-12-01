import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnAtoms

/-! The actual normalized marked near directions and their weights. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def nearDirection (q : Fin nearColumnCount) : Ambient :=
  columnDirection (nearLayout[q.val]!).1 (nearLayout[q.val]!).2 0

theorem nearWeight_ge_one (q : Fin nearColumnCount) : 1 ≤ nearWeight q := by
  rcases he : nearLayout[q.val]! with ⟨j,k⟩
  unfold nearWeight
  rw [he]
  change 1 ≤ ((directionAtoms j k).length:ℝ)*timeWeight k
  have hlen : 1 ≤ ((directionAtoms j k).length:ℝ) := by
    unfold directionAtoms
    split_ifs <;> norm_num
  have hw : 1 ≤ timeWeight k := by
    change (1:ℝ) ≤ (11/10:ℝ)^k.natAbs
    exact one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hlen hw

theorem norm_nearDirection_le (q : Fin nearColumnCount) : ‖nearDirection q‖ ≤ nearWeight q := by
  rcases he : nearLayout[q.val]! with ⟨j,k⟩
  unfold nearDirection nearWeight
  rw [he]
  change ‖injectL j (timeDirection j k 0)‖ ≤ _
  rw [injectL_norm]
  exact timeDirection_norm j k 0

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
