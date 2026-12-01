import RadiiPolynomial.Examples.Marchal.Proof.Signed.Readback
import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization

/-! Realize a checked signed multiplier in the actual weighted coefficient
algebra. Its scalar denominator and signed support remain explicit. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def groupedWitness (_r : Rect) (txt : Array (ℤ×ℤ)) : Array (ℤ×ℤ) := txt

def groupedCheck (r : Rect) (txt : Array (ℤ×ℤ)) : Prop :=
  let data := groupedWitness r txt
  let pol := witnessExpr data
  agrees r.val.re pol.re ∧ agrees r.val.im pol.im ∧
    data.size=address (2*r.k) (2*r.n)+1

instance (r : Rect) (txt : Array (ℤ×ℤ)) : Decidable (groupedCheck r txt) := by
  unfold groupedCheck
  infer_instance

def signedGroupCoeff (r : Rect) (txt : Array (ℤ×ℤ)) (p : ℤ×ℤ) : ℤ×ℤ :=
  if indexed r.k r.n p then
    (groupedWitness r txt)[address (p.1+r.k).toNat (p.2+r.n).toNat]!
  else (0,0)

theorem grouped_value_coeff {r : Rect} (m : Model r) (hW : 2*r.k<W)
    (txt : Array (ℤ×ℤ)) (check : groupedCheck r txt) (p : ℤ×ℤ) :
    toRealSeq m.value p =
      (r.den:ℂ)⁻¹*gauss (signedGroupCoeff r txt p).1 (signedGroupCoeff r txt p).2 := by
  unfold Model.value
  rw [realize_coeff]
  by_cases h : indexed r.k r.n p
  · rw [ite_eq_left h,signedGroupCoeff,ite_eq_left h]
    let i := (p.1+r.k).toNat
    let j := (p.2+r.n).toNat
    obtain ⟨hk,hn⟩ := (indexed_iff_abs _ _ _).mp h
    have hi : i≤2*r.k := by dsimp [i]; omega
    have hj : j≤2*r.n := by dsimp [j]; omega
    have hb : address i j < (groupedWitness r txt).size := by
      rw [check.2.2]
      unfold address
      exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ hj) hi)
    have hri := m.data.re_coeff (i := i) (hi.trans_lt hW) hW j
    have hii := m.data.im_coeff (i := i) (hi.trans_lt hW) hW j
    have hc := witnessExpr_coeff_at (a := groupedWitness r txt) hb
    have hre := agrees_sound check.1
    have him := agrees_sound check.2.1
    change valueCoeff m.data i j = _
    rw [valueCoeff,hri,hii,hre,him]
    have hf := congrArg (fun z : ℤ×ℤ => (r.den:ℂ)⁻¹*gauss z.1 z.2) hc
    simpa only [i,j,getElem!_pos (groupedWitness r txt) (address i j) hb] using hf
  · simp [h,signedGroupCoeff,gauss]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
