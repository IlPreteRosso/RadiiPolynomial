import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RealizedHeadRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SpatialPlanes

/-! Coefficient faces of the decoded finite inverse, raw mode rows,
and the already checked head-output rows. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem shifted_nat_eq (o : ℕ) (k : ℤ) (h : -(o:ℤ) ≤ k) :
    (((k+o).toNat:ℕ):ℤ) - o = k := by
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k+o), add_sub_cancel_right]

private theorem snap_zero : snap 0 = 0 := by
  unfold snap
  rw [zero_mul,zero_add]
  apply Int.floor_eq_iff.mpr
  norm_num

private theorem inverseInt_out (i j : ℕ) (n m : ℤ)
    (h : 24 < n.natAbs ∨ 24 < m.natAbs) : inverseInt i j n m = 0 := by
  have h' : ¬(i ≤ 20 ∧ j ≤ 20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤ 24) := by omega
  rw [inverseInt,inverseCoefficient,ite_eq_right h',snap_zero]

private theorem natShiftAbs_gt (o n : ℕ) (h : 2*o < n) : o < ((n : ℤ) - o).natAbs := by
  have h' : 0 ≤ (n:ℤ)-o := by omega
  have he := Int.natAbs_of_nonneg h'
  omega

set_option maxRecDepth 2048 in
theorem inverseParamRow_coeff (i j : ℕ) (k n m : ℤ) :
    toRealSeq (inverseParamRow i j) (k,n,m) =
      if k=0 ∧ -24≤n ∧ n≤24 ∧ -24≤m ∧ m≤24 then (inverseInt i j n m:ℂ) else 0 := by
  let f := fun a b : ℕ => inverseInt i j ((a:ℤ)-24) ((b:ℤ)-24)
  have hf : ∀ a b, 2*24 < a ∨ 2*24 < b → f a b = 0 := by
    intro a b h
    apply inverseInt_out
    exact h.imp (natShiftAbs_gt 24 a) (natShiftAbs_gt 24 b)
  have h := plane_coeff 24 (by decide) f hf k n m
  change toRealSeq (inverseParamRow i j) (k,n,m) = _ at h
  rw [h]
  simp only [Nat.cast_ofNat]
  by_cases h' : k=0 ∧ -24≤n ∧ n≤24 ∧ -24≤m ∧ m≤24
  · rw [ite_eq_left h',ite_eq_left h']
    have hn : (((n+24).toNat:ℕ):ℤ)-24=n := shifted_nat_eq 24 n h'.2.1
    have hm : (((m+24).toNat:ℕ):ℤ)-24=m := shifted_nat_eq 24 m h'.2.2.2.1
    simp only [f,hn,hm]
  · simp only [ite_eq_right h']

set_option maxRecDepth 2048 in
theorem rawParamRow_coeff (j : ℕ) (k n m : ℤ) :
    toRealSeq (rawParamRow j) (k,n,m) =
      if k=0 ∧ -74≤n ∧ n≤74 ∧ -74≤m ∧ m≤74 then (rawCoeff j n m:ℂ) else 0 := by
  let f := fun a b : ℕ => rawCoeff j ((a:ℤ)-74) ((b:ℤ)-74)
  have hf : ∀ a b, 2*74 < a ∨ 2*74 < b → f a b = 0 := by
    intro a b h
    have hh : 74 < ((a : ℤ)-74).natAbs ∨ 74 < ((b:ℤ)-74).natAbs :=
      h.imp (natShiftAbs_gt 74 a) (natShiftAbs_gt 74 b)
    have he : ¬((j:ℤ).natAbs ≤ 60 ∧ ((a:ℤ)-74).natAbs ≤74 ∧ ((b:ℤ)-74).natAbs ≤74) := by omega
    simp only [f, rawCoeff, ite_eq_right he]
  have h := plane_coeff 74 (by decide) f hf k n m
  change toRealSeq (rawParamRow j) (k,n,m) = _ at h
  rw [h]
  simp only [Nat.cast_ofNat]
  by_cases h' : k=0 ∧ -74≤n ∧ n≤74 ∧ -74≤m ∧ m≤74
  · rw [ite_eq_left h',ite_eq_left h']
    have hn : (((n+74).toNat:ℕ):ℤ)-74=n := shifted_nat_eq 74 n h'.2.1
    have hm : (((m+74).toNat:ℕ):ℤ)-74=m := shifted_nat_eq 74 m h'.2.2.2.1
    simp only [f,hn,hm]
  · simp only [ite_eq_right h']

def headPolynomialRow (i : ℕ) : Family := realizedShift (0,98,98) (headTable3 i)

private theorem headArray_plane (i : ℕ) :
    headArray i = planeArray 196 (fun a b => headCoeff i ((a:ℤ)-98) ((b:ℤ)-98)) := by
  apply Array.ext
  · simp [headArray, planeArray]
  · intro j hj hj'
    simp [headArray,planeArray]

set_option maxRecDepth 2048 in
theorem headPolynomialRow_coeff (i : ℕ) (k n m : ℤ) :
    toRealSeq (headPolynomialRow i) (k,n,m) =
      if k=0 ∧ -98≤n ∧ n≤98 ∧ -98≤m ∧ m≤98 then (headCoeff i n m:ℂ) else 0 := by
  let f := fun a b : ℕ => headCoeff i ((a:ℤ)-98) ((b:ℤ)-98)
  have hf : ∀ a b, 2*98 < a ∨ 2*98 < b → f a b = 0 := by
    intro a b h
    have hh : 98 < ((a : ℤ)-98).natAbs ∨ 98 < ((b:ℤ)-98).natAbs :=
      h.imp (natShiftAbs_gt 98 a) (natShiftAbs_gt 98 b)
    have he : ¬(i ≤ 20 ∧ ((a:ℤ)-98).natAbs ≤98 ∧ ((b:ℤ)-98).natAbs ≤98) := by omega
    simp only [f, headCoeff, ite_eq_right he]
  have he := plane_coeff 98 (by decide) f hf k n m
  rw [headPolynomialRow,headTable3,headArray_plane]
  change toRealSeq (realizedShift (0,(98:ℕ),(98:ℕ)) (arrayPoly 197 (planeArray (2*98) f))) (k,n,m) = _
  rw [he]
  simp only [Nat.cast_ofNat]
  by_cases h' : k=0 ∧ -98≤n ∧ n≤98 ∧ -98≤m ∧ m≤98
  · rw [ite_eq_left h',ite_eq_left h']
    have hn : (((n+98).toNat:ℕ):ℤ)-98=n := shifted_nat_eq 98 n h'.2.1
    have hm : (((m+98).toNat:ℕ):ℤ)-98=m := shifted_nat_eq 98 m h'.2.2.2.1
    simp only [f,hn,hm]
  · simp only [ite_eq_right h']

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
