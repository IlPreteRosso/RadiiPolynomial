import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PlaneRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawArrayCoeffs
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapParam

/-! Finite cosine rows assemble the bilateral spatial coefficients.
The zeroth row contributes once and each positive-frequency row
contributes at both signed frequencies. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

def evenSpatialAtom (j : ℕ) : Family :=
  if j = 0 then 1 else familyAtom ((j:ℤ),0,0) + familyAtom (-(j:ℤ),0,0)

def assembleRows (N : ℕ) (r : ℕ → Family) : Family :=
  ∑ j ∈ Finset.range (N+1), evenSpatialAtom j * r j

private theorem signed_abs_slot (k : ℤ) (j : ℕ) :
    k.natAbs = j ↔ k = j ∨ k = -(j:ℤ) := by
  by_cases h : 0≤k
  · have he := Int.natAbs_of_nonneg h
    omega
  · have h' : 0≤-k := by omega
    have he := Int.natAbs_of_nonneg h'
    rw [Int.natAbs_neg] at he
    omega

private theorem row_slot (j : ℕ) (v : Family) (g : ℤ → ℤ → ℂ)
    (hv : ∀ k n m : ℤ, toRealSeq v (k,n,m) = if k=0 then g n m else 0)
    (k n m : ℤ) :
    toRealSeq (evenSpatialAtom j * v) (k,n,m) = if k.natAbs=j then g n m else 0 := by
  by_cases hj : j=0
  · subst j
    rw [evenSpatialAtom, ite_eq_left rfl, one_mul,hv]
    simp [signed_abs_slot]
  · rw [evenSpatialAtom, ite_eq_right hj, add_mul, toRealSeq_add, Pi.add_apply,
      mul_comm (familyAtom ((j:ℤ),0,0)),mul_comm (familyAtom (-(j:ℤ),0,0)),
      toRealSeq_mul_single, toRealSeq_mul_single, mul_one, mul_one]
    simp only [Prod.mk_sub_mk,sub_zero]
    rw [hv,hv]
    by_cases h₁ : k=j
    · have h₂ : k - (-(j:ℤ)) ≠ 0 := by omega
      have h₃ : k.natAbs = j := (signed_abs_slot _ _).mpr (Or.inl h₁)
      rw [ite_eq_left (sub_eq_zero.mpr h₁), ite_eq_right h₂, ite_eq_left h₃, add_zero]
    · by_cases h₂ : k=-(j:ℤ)
      · have h₃ : k-(j:ℤ) ≠ 0 := by omega
        have h₄ : k.natAbs = j := (signed_abs_slot _ _).mpr (Or.inr h₂)
        rw [ite_eq_right h₃, ite_eq_left (sub_eq_zero.mpr h₂), ite_eq_left h₄, zero_add]
      · have h₃ : k-(j:ℤ) ≠ 0 := by omega
        have h₄ : k-(-(j:ℤ)) ≠ 0 := by omega
        have h₅ : k.natAbs ≠ j := fun he => ((signed_abs_slot _ _).mp he).elim h₁ h₂
        rw [ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₅, add_zero]

theorem spatialRow_coeff (j : ℕ) (v : Family) (g : ℤ → ℤ → ℂ)
    (hv : ∀ k n m : ℤ, toRealSeq v (k,n,m) = if k=0 then g n m else 0)
    (k n m : ℤ) :
    toRealSeq (evenSpatialAtom j * v) (k,n,m) = if k.natAbs=j then g n m else 0 :=
  row_slot j v g hv k n m

theorem assembleRows_coeff (N : ℕ) (r : ℕ → Family) (g : ℕ → ℤ → ℤ → ℂ)
    (hr : ∀ j k n m, toRealSeq (r j) (k,n,m) = if k=0 then g j n m else 0)
    (k n m : ℤ) :
    toRealSeq (assembleRows N r) (k,n,m) =
      if k.natAbs ≤ N then g k.natAbs n m else 0 := by
  rw [assembleRows, toRealSeq_finset_sum]
  simp_rw [fun j => row_slot j (r j) (g j) (hr j) k n m]
  simp [Finset.sum_ite_eq, Finset.mem_range]

theorem rawParamRow_flattened (j : ℕ) (k n m : ℤ) :
    toRealSeq (rawParamRow j) (k,n,m) = if k=0 then (rawCoeff j n m:ℂ) else 0 := by
  rw [rawParamRow_coeff]
  by_cases h : k=0
  · rw [ite_eq_left h]
    by_cases hb : -74≤n ∧ n≤74 ∧ -74≤m ∧ m≤74
    · simp [h,hb]
    · have h' : ¬((j:ℤ).natAbs ≤ 60 ∧ n.natAbs ≤ 74 ∧ m.natAbs ≤74) := by
        intro he
        have hn := Int.natCast_natAbs n
        have hm := Int.natCast_natAbs m
        apply hb
        exact ⟨(abs_le.mp (by omega : |n|≤74)).1, (abs_le.mp (by omega : |n|≤74)).2,
          abs_le.mp (by omega : |m|≤74)⟩
      rw [rawCoeff, ite_eq_right h']
      simp [h,hb]
  · simp [h]

theorem inverseParamRow_flattened (i j : ℕ) (k n m : ℤ) :
    toRealSeq (inverseParamRow i j) (k,n,m) = if k=0 then (inverseInt i j n m:ℂ) else 0 := by
  rw [inverseParamRow_coeff]
  by_cases h : k=0
  · rw [ite_eq_left h]
    by_cases hb : -24≤n ∧ n≤24 ∧ -24≤m ∧ m≤24
    · simp [h,hb]
    · have h' : ¬(i ≤ 20 ∧ j ≤20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤24) := by
        intro he
        have hn := Int.natCast_natAbs n
        have hm := Int.natCast_natAbs m
        apply hb
        exact ⟨(abs_le.mp (by omega : |n|≤24)).1, (abs_le.mp (by omega : |n|≤24)).2,
          abs_le.mp (by omega : |m|≤24)⟩
      have hz : snap 0 = 0 := by
        unfold snap
        rw [zero_mul,zero_add]
        apply Int.floor_eq_iff.mpr
        norm_num
      simp [h,hb,inverseInt,inverseCoefficient,h',hz]
  · simp [h]

theorem headPolynomialRow_flattened (i : ℕ) (k n m : ℤ) :
    toRealSeq (headPolynomialRow i) (k,n,m) = if k=0 then (headCoeff i n m:ℂ) else 0 := by
  rw [headPolynomialRow_coeff]
  by_cases h : k=0
  · rw [ite_eq_left h]
    by_cases hb : -98≤n ∧ n≤98 ∧ -98≤m ∧ m≤98
    · simp [h,hb]
    · have h' : ¬(i ≤ 20 ∧ n.natAbs ≤ 98 ∧ m.natAbs ≤98) := by
        intro he
        have hn := Int.natCast_natAbs n
        have hm := Int.natCast_natAbs m
        apply hb
        exact ⟨(abs_le.mp (by omega : |n|≤98)).1, (abs_le.mp (by omega : |n|≤98)).2,
          abs_le.mp (by omega : |m|≤98)⟩
      simp [h,hb,headCoeff,h']
  · simp [h]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
