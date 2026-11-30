import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ExceptionalRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SignedCoarseGate

/-! Finite support and signed norm bounds for the exact exceptional columns. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators Finset
set_option maxRecDepth 4096

theorem actualJ_le (e : Fin 8) : actualJ e≤8 := (by decide +kernel : ∀ e:Fin 8, actualJ e≤8) e

def exceptionHeadBox : Finset Grid := Icc (-20:ℤ) 20 ×ˢ (Icc (-74:ℤ) 74 ×ˢ Icc (-74:ℤ) 74)
def exceptionTailBox : Finset Grid :=
  ((Icc (-48:ℤ) 48).filter (fun k => 20<k.natAbs)) ×ˢ (Icc (-50:ℤ) 50 ×ˢ Icc (-50:ℤ) 50)

def exceptionHeadAt (e : Fin 8) (p : Grid) : ℤ :=
  exceptionCoeff e p.1.natAbs p.2.1 p.2.2

def exceptionTailAt (e : Fin 8) (p : Grid) : ℤ :=
  rawDerivAt p.1.natAbs (actualJ e) p.2.1 p.2.2

def exceptionHeadWitness (e : Fin 8) : Family :=
  ofRationalTable exceptionHeadBox (fun p => (exceptionHeadAt e p:ℚ)/defectDenom)

def exceptionTailWitness (e : Fin 8) : Family :=
  ofRationalTable exceptionTailBox (fun p => (exceptionTailAt e p:ℚ)/derivativeDenom)

private theorem mem_head_box {k n m : ℤ} :
    (k,n,m) ∈ exceptionHeadBox ↔ k.natAbs≤20 ∧ n.natAbs≤74 ∧ m.natAbs≤74 := by
  simp [exceptionHeadBox,Finset.mem_Icc,abs_bound_iff]

private theorem mem_tail_box {k n m : ℤ} :
    (k,n,m) ∈ exceptionTailBox ↔ (k.natAbs≤48 ∧ 20<k.natAbs) ∧
      n.natAbs≤50 ∧ m.natAbs≤50 := by
  simp [exceptionTailBox,Finset.mem_Icc,abs_bound_iff]

def derivativeHead (j : ℕ) : Family :=
  assembleRows 20 (fun k => projectRow (k:ℤ) (rawJacColumn j))

private theorem rawDeriv_out_spatial (j k : ℕ) (n m : ℤ) (h : j+40<k) : rawDerivAt k j n m=0 := by
  have hminus : 40<((k:ℤ)-j).natAbs := by
    have he := Int.natAbs_of_nonneg (show 0≤(k:ℤ)-j by omega)
    omega
  have hplus : 40<((k:ℤ)+j).natAbs := by
    have he := Int.natAbs_of_nonneg (show 0≤(k:ℤ)+j by positivity)
    omega
  have hne : ¬(k=j ∧ n=0 ∧ m=0) := by omega
  simp [rawDerivAt,derivativeCoeff,not_le_of_gt hminus,not_le_of_gt hplus,hne]

theorem rawJacColumn_split (e : Fin 8) :
    rawJacColumn (actualJ e) = derivativeHead (actualJ e) + exceptionTailWitness e := by
  have hj : actualJ e≤20 := (actualJ_le e).trans (by decide)
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [toRealSeq_add,Pi.add_apply,derivativeHead,
    assembleRows_coeff _ _ (fun d n m => toRealSeq (rawJacColumn (actualJ e)) ((d:ℤ),n,m))
      (fun d a n m => projectRow_coeff (d:ℤ) (rawJacColumn (actualJ e)) (a,n,m)),
    exceptionTailWitness,ofRationalTable_coeff,rawJacColumn_coeff _ hj,rawJacColumn_coeff _ hj,
    Int.natAbs_natCast]
  simp only [mem_tail_box,exceptionTailAt]
  by_cases hk : k.natAbs≤20
  · simp [hk,not_lt_of_ge hk]
  · have hh : 20<k.natAbs := by omega
    rw [ite_eq_right hk,zero_add]
    by_cases h : k.natAbs≤48 ∧ n.natAbs≤50 ∧ m.natAbs≤50
    · rw [ite_eq_left ⟨⟨h.1,hh⟩,h.2⟩,Rat.cast_div,Rat.cast_intCast,
        Complex.ofReal_div,Complex.ofReal_intCast]
      push_cast
      rfl
    · have he : ¬((k.natAbs≤48 ∧ 20<k.natAbs) ∧ n.natAbs≤50 ∧ m.natAbs≤50) := by omega
      rw [ite_eq_right he]
      have hz : rawDerivAt k.natAbs (actualJ e) n m = 0 := by
        by_cases hk' : k.natAbs≤48
        · exact rawDeriv_out _ _ _ _ (by omega)
        · exact rawDeriv_out_spatial _ _ _ _ (by have := actualJ_le e; omega)
      simp [hz]

theorem exceptionTail_zeroHead (e : Fin 8) (p : Grid) (hp : p.1.natAbs≤20) :
    toRealSeq (exceptionTailWitness e) p=0 := by
  rcases p with ⟨k,n,m⟩
  rw [exceptionTailWitness,ofRationalTable_coeff]
  simp only [mem_tail_box,ite_eq_right (by omega : ¬((k.natAbs≤48 ∧ 20<k.natAbs) ∧ n.natAbs≤50 ∧ m.natAbs≤50))]

theorem exceptionalRows_realized (e : Fin 8) :
    assembleRows 20 (exceptionalRow e) = (defectDenom:ℂ) • exceptionHeadWitness e := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [assembleRows_coeff _ _ _ (exceptionalRow_coeff e),toRealSeq_smul,Pi.smul_apply,
    exceptionHeadWitness,ofRationalTable_coeff]
  simp only [mem_head_box,exceptionHeadAt]
  by_cases hk : k.natAbs≤20
  · rw [ite_eq_left hk]
    by_cases hnm : n.natAbs≤74 ∧ m.natAbs≤74
    · rw [ite_eq_left ⟨hk,hnm⟩,Rat.cast_div,Rat.cast_intCast,Complex.ofReal_div,Complex.ofReal_intCast,
        smul_eq_mul]
      push_cast
      field_simp [show (defectDenom:ℂ) ≠ 0 by norm_num [defectDenom,derivativeDenom,scale]]
    · have hh : ¬(k.natAbs≤20 ∧ n.natAbs≤74 ∧ m.natAbs≤74) := by omega
      rw [ite_eq_right hh,smul_zero,exceptionCoeff,ite_eq_right hh,Int.cast_zero]
  · have hh : ¬(k.natAbs≤20 ∧ n.natAbs≤74 ∧ m.natAbs≤74) := by omega
    rw [ite_eq_right hk,ite_eq_right hh,smul_zero]

private theorem headMass_gate : ∀ e : Fin 8,
    (((∑ p ∈ exceptionHeadBox, |exceptionHeadAt e p| : ℤ):ℚ)/defectDenom) ≤
      (spatialMultiplicity (actualJ e):ℚ)/10 := by native_decide

private theorem tailMass_gate : ∀ e : Fin 8,
    (((∑ p ∈ exceptionTailBox, |exceptionTailAt e p| : ℤ):ℚ)/derivativeDenom) ≤
      (spatialMultiplicity (actualJ e):ℚ)/1000 := by native_decide

theorem exceptionHeadWitness_norm (e : Fin 8) :
    ‖exceptionHeadWitness e‖ ≤ (((spatialMultiplicity (actualJ e):ℚ)/10:ℚ):ℝ) :=
  fixedDiv_norm_le exceptionHeadBox (exceptionHeadAt e) (d := defectDenom)
    (r := (spatialMultiplicity (actualJ e):ℚ)/10)
    (by norm_num [defectDenom,derivativeDenom,scale]) (headMass_gate e)

theorem exceptionTailWitness_norm (e : Fin 8) :
    ‖exceptionTailWitness e‖ ≤ (((spatialMultiplicity (actualJ e):ℚ)/1000:ℚ):ℝ) :=
  fixedDiv_norm_le exceptionTailBox (exceptionTailAt e) (d := derivativeDenom)
    (r := (spatialMultiplicity (actualJ e):ℚ)/1000)
    (by norm_num [derivativeDenom,scale]) (tailMass_gate e)

theorem exceptional_lookup : ∀ j:Fin 61, j.val ∈ exceptions → ∃ e:Fin 8, actualJ e=j.val :=
  by decide +kernel

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
