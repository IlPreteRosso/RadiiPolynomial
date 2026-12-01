import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitness

/-! Coverage and column weights for the normalized near-mode representatives. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

def representativeMode (j : Fin 10) (k : ℤ) : ℤ :=
  if 3≤j.val ∧ j.val≤8 then (k.natAbs:ℤ) else k

def eligibleMode (j : Fin 10) (k : ℤ) : Prop :=
  allowedMode j k ∧ ¬(isSine j=true ∧ k=0)

instance (j : Fin 10) (k : ℤ) : Decidable (eligibleMode j k) := by
  unfold eligibleMode
  infer_instance

theorem nearLayout_bound : ∀ q : Fin nearColumnCount, (nearLayout[q.val]!).2.natAbs≤140 := by
  native_decide

private theorem near_coverage_grid : ∀ j : Fin 10, ∀ n : Fin 281,
    let k := (n.val:ℤ)-140
    eligibleMode j k → ∃ q : Fin nearColumnCount,
      nearLayout[q.val]! = (j,representativeMode j k) := by native_decide

theorem near_coverage (j : Fin 10) (k : ℤ) (hk : k.natAbs≤140) (hj : eligibleMode j k) :
    ∃ q : Fin nearColumnCount, nearLayout[q.val]! = (j,representativeMode j k) := by
  let p : Fin 281 := ⟨(k+140).toNat,by omega⟩
  have hp : (p.val:ℤ)-140=k := by dsimp [p]; omega
  have h := near_coverage_grid j p
  rw [hp] at h
  exact h hj

private theorem nearLane_length : ∀ q : Fin nearColumnCount,
    let (j,k) := nearLayout[q.val]!
    (directionAtoms j k).length = if j.val<3 ∨ j=9 ∨ k=0 then 1 else 2 := by native_decide

def nearWeight (q : Fin nearColumnCount) : ℝ :=
  let (j,k) := nearLayout[q.val]!
  ((directionAtoms j k).length:ℝ)*timeWeight k

theorem nearWeight_readback (q : Fin nearColumnCount) :
    nearWeight q=(nearWeightNum q.val:ℝ)/(headWeightDenom:ℝ)^2 := by
  have hh := nearLayout_bound q
  have hl := nearLane_length q
  rcases he : nearLayout[q.val]! with ⟨j,k⟩
  rw [he] at hh hl
  unfold nearWeight nearWeightNum
  rw [he]
  dsimp only
  rw [hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  simp only [timeWeight,headWeightDenom,Nat.cast_pow,Nat.cast_ofNat]
  change _*(11/10:ℝ)^k.natAbs = _/((10:ℝ)^70)^2
  have hpow : ((10:ℝ)^70)^2 = (10:ℝ)^k.natAbs*(10:ℝ)^(140-k.natAbs) := by
    rw [←pow_mul,←pow_add,Nat.add_sub_of_le hh]
  rw [hpow,div_pow]
  field_simp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
