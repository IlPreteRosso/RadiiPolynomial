import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ShiftDecode

/-! The parameter-row decoder shared by the raw residual, finite inverse
entries, and preconditioned head output. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def planeArray (r : ℕ) (f : ℕ → ℕ → ℤ) : Array ℤ :=
  Array.ofFn fun i : Fin (r+197*r+1) => f (i.val%197) (i.val/197)

private theorem planeArray_at (r : ℕ) (f : ℕ → ℕ → ℤ) (p : Index)
    (hn : p.2.1 < 197) (hk : p.1 = 0) (hi : address 197 p < r+197*r+1) :
    (planeArray r f)[address 197 p]?.getD 0 = f p.2.1 p.2.2 := by
  have he : address 197 p = p.2.1+197*p.2.2 := by simp [address,hk]
  have hmod : address 197 p %197 = p.2.1 := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  have hdiv : address 197 p /197 = p.2.2 := by
    rw [he, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hn,zero_add]
  rw [planeArray, Array.getElem?_ofFn, dite_eq_left hi]
  change f (address 197 p %197) (address 197 p /197) = _
  rw [hmod,hdiv]

set_option maxRecDepth 2048 in
theorem plane_coeff (o : ℕ) (ho : 2*o < 197) (f : ℕ → ℕ → ℤ)
    (hf : ∀ n m, 2*o < n ∨ 2*o < m → f n m = 0) (k n m : ℤ) :
    toRealSeq (realizedShift (0,(o:ℤ),(o:ℤ)) (arrayPoly 197 (planeArray (2*o) f))) (k,n,m) =
      if k=0 ∧ -(o:ℤ)≤n ∧ n≤o ∧ -(o:ℤ)≤m ∧ m≤o then
        (f (n+o).toNat (m+o).toNat : ℂ) else 0 := by
  rw [signed_array_coeff (by decide)]
  by_cases h : k=0 ∧ -(o:ℤ)≤n ∧ n≤o ∧ -(o:ℤ)≤m ∧ m≤o
  · rw [ite_eq_left h]
    have hp : 0 ≤ k ∧ 0 ≤ n+o ∧ 0 ≤ m+o := by omega
    have hp0 : nonnegAxes (((k,n,m):Grid)+((0,(o:ℤ),(o:ℤ)):Grid)) := by
      simpa only [nonnegAxes, Prod.mk_add_mk, Prod.fst, Prod.snd, add_zero] using hp
    rw [ite_eq_left hp0]
    simp only [natAxes, Prod.mk_add_mk, add_zero]
    let i : Index := (k.toNat, (n+o).toNat, (m+o).toNat)
    have h₁ : i.1 = 0 := by dsimp [i]; omega
    have h₂ : i.2.1 ≤ 2*o := by dsimp [i]; omega
    have h₃ : i.2.2 ≤ 2*o := by dsimp [i]; omega
    have h₂' : i.2.1 < 197 := by omega
    have h₃' : i.2.2 < 197 := by omega
    have hsz : address 197 i < 2*o+197*(2*o)+1 := by
      change i.2.1+197*(i.2.2+197*i.1)<2*o+197*(2*o)+1
      omega
    change (if i.2.1 < 197 ∧ i.2.2 < 197 then
      ((planeArray (2*o) f)[address 197 i]?.getD 0 : ℂ) else 0) = _
    rw [ite_eq_left ⟨h₂',h₃'⟩, planeArray_at _ _ _ h₂' h₁ hsz]
  · rw [ite_eq_right h]
    by_cases hp0 : nonnegAxes (((k,n,m):Grid)+((0,(o:ℤ),(o:ℤ)):Grid))
    · rw [ite_eq_left hp0]
      simp only [natAxes, Prod.mk_add_mk, add_zero]
      have hp : 0 ≤ k ∧ 0 ≤ n+o ∧ 0 ≤ m+o := by
        simpa only [nonnegAxes, Prod.mk_add_mk, Prod.fst, Prod.snd, add_zero] using hp0
      let i : Index := (k.toNat, (n+o).toNat, (m+o).toNat)
      change (if i.2.1 < 197 ∧ i.2.2 < 197 then
        ((planeArray (2*o) f)[address 197 i]?.getD 0 : ℂ) else 0) = 0
      split
      · rename_i hb
        by_cases hs : address 197 i < 2*o+197*(2*o)+1
        · have ha : i.2.1+197*(i.2.2+197*i.1)<2*o+197*(2*o)+1 := hs
          have h₁ : i.1 = 0 := by omega
          rw [planeArray_at _ _ _ hb.1 h₁ hs]
          have hnm : 2*o < i.2.1 ∨ 2*o < i.2.2 := by dsimp [i] at *; omega
          rw [hf _ _ hnm, Int.cast_zero]
        · have hnone : (planeArray (2*o) f)[address 197 i]? = none := by
            simp [planeArray]
            omega
          simp [hnone]
      · rfl
    · rw [ite_eq_right hp0]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
