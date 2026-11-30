import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial
import Mathlib.Algebra.MonoidAlgebra.Grading

/-! Soundness of mixed-radix polynomial transport on a no-carry box. -/
noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
open Polynomial Finset AddMonoidAlgebra
open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

abbrev Index := ℕ × ℕ × ℕ
abbrev Poly3 := AddMonoidAlgebra ℤ Index

def address (w : ℕ) : Index →+ ℕ where
  toFun i := i.2.1 + w * (i.2.2 + w*i.1)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring

def unaddress (w i : ℕ) : Index := (i/(w*w), i%w, (i/w)%w)

theorem address_unaddress (w i : ℕ) :
    address w (unaddress w i) = i := by
  change i%w + w*((i/w)%w + w*(i/(w*w))) = i
  rw [← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]

theorem unaddress_address {w : ℕ} (hw : 0 < w) (i : Index)
    (h₁ : i.2.1 < w) (h₂ : i.2.2 < w) :
    unaddress w (address w i) = i := by
  rcases i with ⟨k,n,m⟩
  change ((n+w*(m+w*k))/(w*w),(n+w*(m+w*k))%w,((n+w*(m+w*k))/w)%w) = (k,n,m)
  have hq : (n+w*(m+w*k))/w = m+w*k := by
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt h₁, zero_add]
  have hq' : (m+w*k)/w = k := by
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt h₂, zero_add]
  rw [← Nat.div_div_eq_div_mul, hq, hq']
  simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂, Nat.mul_comm w]

def flatten (w : ℕ) : Poly3 →+* ℤ[X] where
  toFun x := ⟨mapDomain (address w) x⟩
  map_zero' := by simp
  map_one' := by simp [mapDomain_one]
  map_add' a b := by simp [mapDomain_add]
  map_mul' a b := by simp [mapDomain_mul]

theorem flatten_single (w : ℕ) (i : Index) (z : ℤ) :
    flatten w (single i z) = monomial (address w i) z := by
  simp [flatten, mapDomain_single, ofFinsupp_single]

def carryBox (w : ℕ) : Set Index := {i | i.2.1 < w ∧ i.2.2 < w}

theorem flatten_injOn (w : ℕ) (hw : 0 < w) :
    Set.InjOn (flatten w) {q : Poly3 | (q.coeff.support : Set Index) ⊆ carryBox w} := by
  have ha : Set.InjOn (address w) (carryBox w) := by
    intro i hi j hj h
    exact (unaddress_address hw i hi.1 hi.2).symm.trans
      ((congrArg (unaddress w) h).trans (unaddress_address hw j hj.1 hj.2))
  intro a ha' b hb' h
  have hf : (a.coeff.mapDomain (address w)) = b.coeff.mapDomain (address w) := by
    exact congrArg (fun q : ℤ[X] => q.toFinsupp.coeff) h
  exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn _ ha ha' hb' hf)

def arrayPoly (w : ℕ) (a : Array ℤ) : Poly3 :=
  ∑ i ∈ Finset.range a.size, single (unaddress w i) (a[i]?.getD 0)

theorem arrayPoly_flattens (w : ℕ) (a : Array ℤ) (d : ℕ) (hd : a.size ≤ 2^d) :
    flatten w (arrayPoly w a) = (table a 0 d).poly := by
  ext n
  rw [arrayPoly, map_sum, finsetSum_coeff, table_coeff]
  simp only [flatten_single, address_unaddress, coeff_monomial, zero_add, Finset.sum_ite_eq']
  by_cases hn : n < a.size
  · simp [Finset.mem_range, hn, hn.trans_le hd]
  · simp [Finset.mem_range, hn]

theorem support_mul_rect {a b : Poly3} {i j : Index}
    (ha : ∀ p ∈ a.coeff.support, p.1 ≤ i.1 ∧ p.2.1 ≤ i.2.1 ∧ p.2.2 ≤ i.2.2)
    (hb : ∀ p ∈ b.coeff.support, p.1 ≤ j.1 ∧ p.2.1 ≤ j.2.1 ∧ p.2.2 ≤ j.2.2) :
    ∀ p ∈ (a*b).coeff.support,
      p.1 ≤ (i+j).1 ∧ p.2.1 ≤ (i+j).2.1 ∧ p.2.2 ≤ (i+j).2.2 := by
  classical
  intro p hp
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset a b hp)
  rcases ha u hu with ⟨h₁,h₂,h₃⟩
  rcases hb v hv with ⟨h₄,h₅,h₆⟩
  exact ⟨Nat.add_le_add h₁ h₄, Nat.add_le_add h₂ h₅, Nat.add_le_add h₃ h₆⟩

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation.Box
