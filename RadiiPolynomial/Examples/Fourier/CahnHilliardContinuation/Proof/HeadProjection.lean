import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ParameterRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FoldedRows

/-! Readback and assembly for the actual 21 low spatial rows.
The head is a finite free module over the parameter coefficient algebra. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

def rowFamily (x : ParameterRows) (j : ℕ) : Family :=
  if hj : j<21 then ((x ⟨j,hj⟩ : parameterRing) : Family) else 0

private theorem rowFamily_cosine (x : ParameterRows) (j : ℕ) : CosineFamily (rowFamily x j) := by
  unfold rowFamily
  split_ifs with h
  · exact (x ⟨j,h⟩).property.1
  · constructor <;> simp [toRealSeq_zero]

private theorem rowFamily_band (x : ParameterRows) (j : ℕ) : SpatialBand 0 (rowFamily x j) := by
  unfold rowFamily
  split_ifs with h
  · exact (x ⟨j,h⟩).property.2
  · intro n _
    simp [toRealSeq_zero]

theorem rowFamily_coord (x : ParameterRows) (j : ℕ) (k n m : ℤ) :
    toRealSeq (rowFamily x j) (k,n,m) =
      if k=0 then toRealSeq (rowFamily x j) (0,n,m) else 0 := by
  by_cases h : k=0
  · rw [h,ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact rowFamily_band x j (k,n,m) (by simpa using h)

theorem assembleRows_parameter_cosine (N : ℕ) (x : ℕ → Family)
    (hx : ∀ j, CosineFamily (x j) ∧ SpatialBand 0 (x j)) :
    CosineFamily (assembleRows N x) := by
  let f := fun j (n m : ℤ) => toRealSeq (x j) (0,n,m)
  have hf : ∀ j k n m, toRealSeq (x j) (k,n,m) = if k=0 then f j n m else 0 := by
    intro j k n m
    by_cases h : k=0
    · subst k
      rw [ite_eq_left rfl]
    · rw [ite_eq_right h]
      exact (hx j).2 (k,n,m) (by simpa using h)
  constructor
  · rintro ⟨k,n,m⟩
    rw [assembleRows_coeff N _ _ hf,assembleRows_coeff N _ _ hf,Int.natAbs_neg]
  · rintro ⟨k,n,m⟩
    rw [assembleRows_coeff N _ _ hf,assembleRows_coeff N _ _ hf]
    unfold f
    rw [(hx k.natAbs).1.param₁ (0,n,m)]
  · rintro ⟨k,n,m⟩
    rw [assembleRows_coeff N _ _ hf,assembleRows_coeff N _ _ hf]
    unfold f
    rw [(hx k.natAbs).1.param₂ (0,n,m)]
  · rintro ⟨k,n,m⟩
    rw [assembleRows_coeff N _ _ hf]
    split_ifs
    · exact (hx k.natAbs).1.real (0,n,m)
    · simp

private theorem rowFamily_add (x y : ParameterRows) (j : ℕ) :
    rowFamily (x+y) j = rowFamily x j + rowFamily y j := by
  unfold rowFamily
  split_ifs <;> simp

private theorem rowFamily_zero (j : ℕ) : rowFamily 0 j = 0 := by
  unfold rowFamily
  split_ifs <;> simp

def cosineHeadWrite : ParameterRows →+ CosineCoefficients where
  toFun x := ⟨assembleRows 20 (rowFamily x), cosine_mem
    (assembleRows_parameter_cosine 20 _ (fun j => ⟨rowFamily_cosine x j,rowFamily_band x j⟩))⟩
  map_zero' := by
    apply Subtype.ext
    change assembleRows 20 (rowFamily 0)=0
    simp [assembleRows,rowFamily_zero]
  map_add' x y := by
    apply Subtype.ext
    change assembleRows 20 (rowFamily (x+y)) = assembleRows 20 (rowFamily x)+assembleRows 20 (rowFamily y)
    simp [assembleRows,rowFamily_add,mul_add,Finset.sum_add_distrib]

private theorem headWrite_coeff (r : ParameterRows) (k n m : ℤ) :
    toRealSeq (cosineHeadWrite r : Family) (k,n,m) =
      if k.natAbs≤20 then toRealSeq (rowFamily r k.natAbs) (0,n,m) else 0 := by
  change toRealSeq (assembleRows 20 (rowFamily r)) (k,n,m) = _
  exact assembleRows_coeff _ _ _ (rowFamily_coord r) _ _ _

theorem cosineHead_read_write (r : ParameterRows) :
    cosineHeadRead (cosineHeadWrite r) = r := by
  funext j
  apply Subtype.ext
  apply ext_toRealSeq
  funext z
  rcases z with ⟨k,n,m⟩
  change toRealSeq (projectRow (j.val:ℤ) (cosineHeadWrite r : Family)) (k,n,m) =
    toRealSeq (r j:Family) (k,n,m)
  rw [projectRow_coeff]
  by_cases hk : k=0
  · subst k
    rw [ite_eq_left rfl,headWrite_coeff,Int.natAbs_natCast]
    have hj : j.val≤20 := by omega
    rw [ite_eq_left hj,rowFamily,dite_eq_left j.isLt]
  · have hp : 0<k.natAbs := Int.natAbs_pos.mpr hk
    rw [ite_eq_right hk,(r j).property.2 (k,n,m) hp]

theorem cosineHead_project_coeff (x : CosineCoefficients) (k n m : ℤ) :
    toRealSeq (cosineHeadWrite (cosineHeadRead x) : Family) (k,n,m) =
      if k.natAbs≤20 then toRealSeq (x:Family) (k,n,m) else 0 := by
  rw [headWrite_coeff]
  by_cases h : k.natAbs≤20
  · rw [ite_eq_left h,ite_eq_left h,rowFamily,dite_eq_left (by omega : k.natAbs<21)]
    change toRealSeq (projectRow (k.natAbs:ℤ) (x:Family)) (0,n,m)=_
    rw [projectRow_coeff,ite_eq_left rfl]
    obtain hk|hk := Int.natAbs_eq k
    · rw [←hk]
    · have hz := congrArg Neg.neg hk
      simp only [neg_neg] at hz
      rw [←hz,(cosine_state x).spatial (k,n,m)]
  · rw [ite_eq_right h,ite_eq_right h]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
