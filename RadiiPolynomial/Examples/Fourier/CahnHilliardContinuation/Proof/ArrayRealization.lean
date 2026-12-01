import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedBoxProof
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Numbers
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! The packed coefficient tables have an algebraic realization in the
actual trilinear Fourier/Chebyshev coefficient carrier. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
open Finset
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

private instance (w : ℕ) (p : Index) : Decidable (p ∈ carryBox w) :=
  inferInstanceAs (Decidable (p.2.1 < w ∧ p.2.2 < w))

theorem arrayPoly_coeff_at {w : ℕ} (hw : 0 < w) (a : Array ℤ) (p : Index) :
    (arrayPoly w a).coeff p =
      if p ∈ carryBox w then a[address w p]?.getD 0 else 0 := by
  rw [arrayPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hc : p ∈ carryBox w
  · rw [ite_eq_left hc]
    rw [Finset.sum_eq_single (address w p)]
    · rw [unaddress_address hw p hc.1 hc.2, ite_eq_left rfl]
    · intro q hq hne
      apply ite_eq_right
      intro h
      apply hne
      rw [← h, address_unaddress]
    · intro he
      have hq : ¬address w p < a.size := by simpa using he
      simp [hq]
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro q _
    apply ite_eq_right
    intro h
    apply hc
    rw [← h]
    exact ⟨Nat.mod_lt _ hw, Nat.mod_lt _ hw⟩

def Rect (a : Poly3) (b : Index) : Prop :=
  ∀ i ∈ a.coeff.support, i.1 ≤ b.1 ∧ i.2.1 ≤ b.2.1 ∧ i.2.2 ≤ b.2.2

theorem Rect.mul {a b : Poly3} {i j : Index} (ha : Rect a i) (hb : Rect b j) :
    Rect (a*b) (i+j) := support_mul_rect ha hb

theorem Rect.add {a b : Poly3} {r : Index} (ha : Rect a r) (hb : Rect b r) :
    Rect (a+b) r := by
  intro i hi
  by_cases h : i ∈ a.coeff.support
  · exact ha i h
  · have hb' : i ∈ b.coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.notMem_support_iff.mp h, zero_add] at hi
      exact Finsupp.mem_support_iff.mpr hi
    exact hb i hb'

theorem Rect.mono {a : Poly3} {i j : Index} (ha : Rect a i)
    (h₁ : i.1 ≤ j.1) (h₂ : i.2.1 ≤ j.2.1) (h₃ : i.2.2 ≤ j.2.2) :
    Rect a j := by
  intro p hp
  obtain ⟨hp₁,hp₂,hp₃⟩ := ha p hp
  exact ⟨hp₁.trans h₁, hp₂.trans h₂, hp₃.trans h₃⟩

theorem Rect.single (i : Index) (r : ℤ) :
    Rect (AddMonoidAlgebra.single i r) i := by
  intro j hj
  have h : j = i := Finset.mem_singleton.mp ((Finsupp.support_single_subset) hj)
  subst j
  simp

theorem Rect.carry {a : Poly3} {i : Index} {w : ℕ}
    (h : Rect a i) (h₁ : i.2.1 < w) (h₂ : i.2.2 < w) :
    (a.coeff.support : Set Index) ⊆ carryBox w := by
  intro p hp
  exact ⟨(h p hp).2.1.trans_lt h₁,(h p hp).2.2.trans_lt h₂⟩

theorem arrayPoly_rect {w : ℕ} (hw : 0 < w) (a : Array ℤ) (r : Index)
    (hs : ∀ p ∈ carryBox w, a[address w p]?.getD 0 ≠ 0 →
      p.1 ≤ r.1 ∧ p.2.1 ≤ r.2.1 ∧ p.2.2 ≤ r.2.2) :
    Rect (arrayPoly w a) r := by
  intro p hp
  rw [Finsupp.mem_support_iff, arrayPoly_coeff_at hw] at hp
  by_cases hc : p ∈ carryBox w
  · exact hs p hc (by simpa only [ite_eq_left hc] using hp)
  · simp [hc] at hp

def natGrid (i : Index) : Grid := (i.1, i.2.1, i.2.2)

private def atomHom : Multiplicative Index →* Family where
  toFun i := familyAtom (natGrid i.toAdd)
  map_one' := one_eq_single_zero.symm
  map_mul' i j := by
    change familyAtom (natGrid (i.toAdd+j.toAdd)) = familyAtom (natGrid i.toAdd) *
      familyAtom (natGrid j.toAdd)
    rw [single_mul_single, mul_one]
    simp only [natGrid, Prod.fst_add, Prod.snd_add, Nat.cast_add, Prod.mk_add_mk]

def familyRealize : Poly3 →+* Family :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom Family) atomHom
    (fun x y => Commute.all (x : Family) (atomHom y))

theorem familyRealize_single (i : Index) (r : ℤ) :
    familyRealize (AddMonoidAlgebra.single i r) = single (natGrid i) (r : ℂ) := by
  rw [familyRealize, AddMonoidAlgebra.liftNCRingHom_single]
  change (r : Family) * familyAtom (natGrid i) = _
  rw [single_smul, Algebra.smul_def, map_intCast]

def realizedShift (offset : Grid) (a : Poly3) : Family :=
  familyAtom (-offset) * familyRealize a

theorem realizedShift_add (o : Grid) (a b : Poly3) :
    realizedShift o (a+b) = realizedShift o a + realizedShift o b := by
  simp only [realizedShift, map_add, mul_add]

theorem realizedShift_mul (o p : Grid) (a b : Poly3) :
    realizedShift (o+p) (a*b) = realizedShift o a * realizedShift p b := by
  simp only [realizedShift, map_mul, neg_add]
  rw [show familyAtom (-o + -p) = familyAtom (-o) * familyAtom (-p) by
    rw [single_mul_single, mul_one]]
  ring

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
