import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.FibreRaw

/-! Spatial reflection of the Marchal fibre at zero angular frequency. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open scoped BigOperators Matrix

noncomputable section

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11 / 10
  norm_num⟩

/-- Reflection in the plane of the second and third spatial coordinates,
including its action on the first acceleration gauge. -/
def planarFlip (y : Fibre) : Fibre :=
  WithLp.toLp 1 (fun j => if j = 1 ∨ j = 3 ∨ j = 6 then -y j else y j)

theorem planarFlip_apply (y : Fibre) (j : Fin 10) :
    planarFlip y j = if j = 1 ∨ j = 3 ∨ j = 6 then -y j else y j := rfl

theorem planarFlip_sub (y z : Fibre) :
    planarFlip (y - z) = planarFlip y - planarFlip z := by
  ext j
  by_cases h : j = 1 ∨ j = 3 ∨ j = 6
  · simp [planarFlip_apply, h, sub_eq_add_neg, add_comm]
  · simp [planarFlip_apply, h]

theorem norm_planarFlip (y : Fibre) : ‖planarFlip y‖ = ‖y‖ := by
  rw [sumNorm, sumNorm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = 1 ∨ j = 3 ∨ j = 6 <;> simp [planarFlip_apply, h]

theorem norm_planarFlip_sub (y z : Fibre) :
    ‖planarFlip y - planarFlip z‖ = ‖y - z‖ := by
  rw [← planarFlip_sub, norm_planarFlip]

theorem planarFlip_marks {y : Fibre} (hy : hasFibreMarks y) :
    hasFibreMarks (planarFlip y) := by
  constructor
  · intro j k hj
    by_cases h : j = 1 ∨ j = 3 ∨ j = 6
    · simp only [planarFlip_apply, ite_eq_left h, toRealSeq_neg, Pi.neg_apply,
        hy.1 j k hj, mul_neg]
    · simpa only [planarFlip_apply, ite_eq_right h] using hy.1 j k hj
  · intro j k hk
    by_cases h : j = 1 ∨ j = 3 ∨ j = 6
    · simp only [planarFlip_apply, ite_eq_left h, toRealSeq_neg, Pi.neg_apply,
        hy.2 j k hk, neg_zero]
    · simpa only [planarFlip_apply, ite_eq_right h] using hy.2 j k hk

theorem planarFlip_fixed_zero {y : Fibre} (hy : planarFlip y = y) :
    y 1 = 0 ∧ y 3 = 0 ∧ y 6 = 0 := by
  have hz (j : Fin 10) (hj : j = 1 ∨ j = 3 ∨ j = 6) : y j = 0 := by
    have h := congrArg (fun z : Fibre => z j) hy
    rw [planarFlip_apply, ite_eq_left hj] at h
    apply ext_toRealSeq
    funext k
    have hk := congrArg (fun f => toRealSeq f k) h
    simp only [toRealSeq_neg, Pi.neg_apply] at hk
    simp only [toRealSeq_zero, Pi.zero_apply]
    exact CharZero.neg_eq_self_iff.mp hk
  exact ⟨hz 1 (Or.inl rfl), hz 3 (Or.inr (Or.inl rfl)), hz 6 (Or.inr (Or.inr rfl))⟩

private theorem fibreDelta_neg (s : ℝ) (f : FourierL1 sourceWeight) :
    fibreDelta s (-f) = -fibreDelta s f := by
  simp only [fibreDelta, map_neg, neg_sub_neg, neg_sub]

/-- At zero frequency the Coriolis coupling vanishes, so the lower-order
rows carry exactly the same reflection signs as the state lanes. -/
theorem planarFlip_lowerOrder (y : Fibre) (j : Fin 10) :
    fibreLowerOrder 0 (planarFlip y) j =
      if j = 1 ∨ j = 3 ∨ j = 6 then -fibreLowerOrder 0 y j
      else fibreLowerOrder 0 y j := by
  fin_cases j <;> simp [fibreLowerOrder, planarFlip_apply, fibreDelta_neg, mul_neg, neg_mul]
  abel

private theorem planarFlip_derivativeRows (y : Fibre) (j : Fin 10) (k : ℤ) :
    fibreDerivativeRows (planarFlip y) j k =
      if j = 1 ∨ j = 3 ∨ j = 6 then -fibreDerivativeRows y j k
      else fibreDerivativeRows y j k := by
  fin_cases j <;> simp [fibreDerivativeRows, planarFlip_apply, toRealSeq_neg]

/-- The raw zero-frequency fibre equations commute with spatial reflection
at every Fourier mode, including the unbounded time derivative. -/
theorem planarFlip_raw (y : Fibre) (j : Fin 10) (k : ℤ) :
    fibreRaw 0 (planarFlip y) j k =
      if j = 1 ∨ j = 3 ∨ j = 6 then -fibreRaw 0 y j k else fibreRaw 0 y j k := by
  rw [fibreRaw, planarFlip_derivativeRows, planarFlip_lowerOrder]
  by_cases h : j = 1 ∨ j = 3 ∨ j = 6
  · simp [h, fibreRaw, toRealSeq_neg, add_comm]
  · simp [h, fibreRaw]

theorem planarFlip_raw_zero {y : Fibre} (h : ∀ j k, fibreRaw 0 y j k = 0) :
    ∀ j k, fibreRaw 0 (planarFlip y) j k = 0 := by
  intro j k
  rw [planarFlip_raw, h j k, neg_zero, ite_self]


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
