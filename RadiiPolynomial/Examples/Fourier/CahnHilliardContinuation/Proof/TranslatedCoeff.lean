import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ArrayRealization

/-! Scalar coefficient faces for the shifted multivariate realization. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset

private theorem natGrid_injective : Function.Injective natGrid := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  simp only [natGrid, Prod.mk.injEq, Nat.cast_inj] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

theorem realizedShift_single (o : Grid) (i : Index) (z : ℤ) :
    realizedShift o (AddMonoidAlgebra.single i z) =
      single (natGrid i-o) (z : ℂ) := by
  rw [realizedShift, familyRealize_single, single_mul_single, one_mul]
  congr 1
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

theorem realizedShift_finite (o : Grid) (x : Poly3) :
    realizedShift o x =
      ∑ i ∈ x.coeff.support, single (natGrid i-o) (x.coeff i : ℂ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  simp only [Finsupp.sum, realizedShift, map_sum, mul_sum, familyRealize_single, single_mul_single, one_mul]
  simp only [sub_eq_add_neg, add_comm (-o)]

theorem realizedShift_at (o : Grid) (x : Poly3) (i : Index) :
    toRealSeq (realizedShift o x) (natGrid i-o) = (x.coeff i : ℂ) := by
  rw [realizedShift_finite, toRealSeq_finset_sum]
  simp only [toRealSeq_single, sub_left_inj, natGrid_injective.eq_iff]
  by_cases hi : i ∈ x.coeff.support
  · simp [hi]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

theorem realizedShift_at_of_no_index (o n : Grid) (x : Poly3)
    (h : ∀ i : Index, n+o ≠ natGrid i) : toRealSeq (realizedShift o x) n = 0 := by
  rw [realizedShift_finite, toRealSeq_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply (toRealSeq_single _ _ _).trans
  apply ite_eq_right
  intro he
  apply h i
  rw [he, sub_add_cancel]

theorem realizedShift_array_at {w : ℕ} (hw : 0 < w) (o : Grid) (a : Array ℤ) (i : Index) :
    toRealSeq (realizedShift o (arrayPoly w a)) (natGrid i-o) =
      if i.2.1 < w ∧ i.2.2 < w then (a[address w i]?.getD 0 : ℂ) else 0 := by
  rw [realizedShift_at, arrayPoly_coeff_at hw]
  by_cases h : i.2.1 < w ∧ i.2.2 < w
  · have h' : i ∈ carryBox w := h
    simp only [ite_eq_left h', ite_eq_left h]
  · have h' : i ∉ carryBox w := h
    simp only [ite_eq_right h', ite_eq_right h, Int.cast_zero]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
