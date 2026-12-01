import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.TranslatedCoeff

/-! Reindex a shifted polynomial row at any signed coefficient. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def nonnegAxes (i : Grid) : Prop := 0 ≤ i.1 ∧ 0 ≤ i.2.1 ∧ 0 ≤ i.2.2
instance (i : Grid) : Decidable (nonnegAxes i) :=
  inferInstanceAs (Decidable (0 ≤ i.1 ∧ 0 ≤ i.2.1 ∧ 0 ≤ i.2.2))

def natAxes (i : Grid) : Index := (i.1.toNat,i.2.1.toNat,i.2.2.toNat)

theorem natGrid_natAxes (i : Grid) (h : nonnegAxes i) : natGrid (natAxes i) = i := by
  rcases i with ⟨k,n,m⟩
  obtain ⟨hk,hn,hm⟩ := h
  simp [natGrid, natAxes, hk, hn, hm]

theorem signed_array_coeff {w : ℕ} (hw : 0 < w) (o n : Grid) (a : Array ℤ) :
    toRealSeq (realizedShift o (arrayPoly w a)) n =
      if nonnegAxes (n+o) then
        let i := natAxes (n+o)
        if i.2.1 < w ∧ i.2.2 < w then (a[address w i]?.getD 0 : ℂ) else 0
      else 0 := by
  by_cases h : nonnegAxes (n+o)
  · rw [ite_eq_left h]
    have he : natGrid (natAxes (n+o)) - o = n := by
      rw [natGrid_natAxes _ h, add_sub_cancel_right]
    simpa only [he] using realizedShift_array_at hw o a (natAxes (n+o))
  · rw [ite_eq_right h]
    apply realizedShift_at_of_no_index
    intro i he
    apply h
    rw [he]
    simp [natGrid, nonnegAxes]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
