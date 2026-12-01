import RadiiPolynomial.Examples.Marchal.Proof.Center.RealizeRect
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Fourier synthesis and coefficient readback of a checked rectangle. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial.Rectangular
open Polynomial Complex
open scoped Polynomial BigOperators

noncomputable section

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11/10
  norm_num⟩

theorem Rmap_atom (c : ℂ) (p : ℤ×ℤ) : Rmap c * atom p = single p c := by
  rw [Rmap,← Algebra.smul_def,atom]
  exact (single_smul p c).symm

theorem Rmap_single (c z : ℂ) (p : ℤ×ℤ) :
    Rmap c * (single p z : Family) = single p (c*z) := by
  rw [Rmap, ← Algebra.smul_def, single_smul p z, smul_smul, ← single_smul]

private theorem atom_pow_left (k : ℕ) : atom (1,0) ^ k = atom (k,0) := by
  rw [atom_pow]
  congr 1
  ext <;> simp

private theorem atom_pow_right (n : ℕ) : atom (0,1) ^ n = atom (0,n) := by
  rw [atom_pow]
  congr 1
  ext <;> simp

theorem evalTime_sum (q : ℤ[X]) {k : ℕ} (hk : q.natDegree ≤ k) :
    evalTime q = ∑ i ∈ Finset.range (k+1), single ((i:ℤ),0) (q.coeff i:ℂ) := by
  unfold evalTime
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hk)]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_pow_left, ← Rmap_atom, Rmap]
  simp

theorem evalFamily_sum (q : Biv) {k n : ℕ} (h : Box q k n) :
    evalFamily q = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+1),
      single ((i:ℤ),(j:ℤ)) (((q.coeff j).coeff i):ℂ) := by
  unfold evalFamily
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h.outer)]
  apply Finset.sum_congr rfl
  intro j _
  rw [evalTime_sum _ (h.rows j), Finset.sum_mul, atom_pow_right, atom]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_mul_single]
  simp

private theorem single_add_coeff (p : ℤ×ℤ) (x y : ℂ) :
    (single p x : Family) + single p y = single p (x+y) := by
  rw [single_smul p x,single_smul p y,single_smul p (x+y),add_smul]

def gauss (a b : ℤ) : ℂ := (a:ℂ) + I*(b:ℂ)

theorem complexValue_sum {a b : Biv} {k n : ℕ}
    (ha : Box a k n) (hb : Box b k n) :
    complexValue a b = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+1),
      single ((i:ℤ),(j:ℤ)) (gauss ((a.coeff j).coeff i) ((b.coeff j).coeff i)) := by
  rw [complexValue, evalFamily_sum _ ha, evalFamily_sum _ hb, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rmap_single, single_add_coeff, gauss]

def valueCoeff {r : Rect} (a : Meaning r) (i j : ℕ) : ℂ :=
  (r.den:ℂ)⁻¹ * gauss ((a.re.coeff j).coeff i) ((a.im.coeff j).coeff i)

def signedIndex (k n i j : ℕ) : ℤ×ℤ := ((i:ℤ)-k,(j:ℤ)-n)

theorem realize_sum {r : Rect} (a : Meaning r) :
    realize a = ∑ j ∈ Finset.range (2*r.n+1), ∑ i ∈ Finset.range (2*r.k+1),
      single (signedIndex r.k r.n i j) (valueCoeff a i j) := by
  rw [realize, complexValue_sum a.re_box a.im_box, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitFor, mul_assoc, atom, single_mul_single, one_mul, Rmap_single]
  simp only [signedIndex, valueCoeff, Prod.mk_add_mk]
  congr 2 <;> ring

def indexed (k n : ℕ) (p : ℤ×ℤ) : Prop :=
  (-((k:ℤ)) ≤ p.1 ∧ p.1 ≤ (k:ℤ)) ∧ (-((n:ℤ)) ≤ p.2 ∧ p.2 ≤ (n:ℤ))

instance (k n : ℕ) (p : ℤ×ℤ) : Decidable (indexed k n p) := by
  unfold indexed
  infer_instance

theorem single_sum_coeff (k n : ℕ) (f : ℕ → ℕ → ℂ) (p : ℤ×ℤ) :
    toRealSeq (∑ j ∈ Finset.range (2*n+1), ∑ i ∈ Finset.range (2*k+1),
      (single (signedIndex k n i j) (f i j) : Family)) p =
        if indexed k n p then f (p.1+k).toNat (p.2+n).toNat else 0 := by
  classical
  simp_rw [toRealSeq_finset_sum, toRealSeq_single]
  by_cases hp : indexed k n p
  · rw [ite_eq_left hp]
    have hp' : (-((k:ℤ)) ≤ p.1 ∧ p.1 ≤ (k:ℤ)) ∧ (-((n:ℤ)) ≤ p.2 ∧ p.2 ≤ (n:ℤ)) := hp
    have h₁ : (((p.1+k).toNat : ℕ):ℤ)-k = p.1 := by omega
    have h₂ : (((p.2+n).toNat : ℕ):ℤ)-n = p.2 := by omega
    rw [Finset.sum_eq_single (p.2+n).toNat]
    · rw [Finset.sum_eq_single (p.1+k).toNat]
      · have h : p = signedIndex k n (p.1+k).toNat (p.2+n).toNat :=
          Prod.ext h₁.symm h₂.symm
        rw [ite_eq_left h]
      · intro i _ hi
        apply ite_eq_right
        intro hh
        have he := congrArg Prod.fst hh
        change p.1 = (i:ℤ)-k at he
        apply hi
        omega
      · intro hi
        exact False.elim (hi (Finset.mem_range.mpr (by omega)))
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      intro hh
      have he := congrArg Prod.snd hh
      change p.2 = (j:ℤ)-n at he
      apply hj
      omega
    · intro hj
      exact False.elim (hj (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    apply ite_eq_right
    intro hh
    apply hp
    have h₁ := Finset.mem_range.mp hi
    have h₂ := Finset.mem_range.mp hj
    rw [hh]
    simp only [indexed,signedIndex]
    omega

theorem realize_coeff {r : Rect} (a : Meaning r) (p : ℤ×ℤ) :
    toRealSeq (realize a) p =
      if indexed r.k r.n p then valueCoeff a (p.1+r.k).toNat (p.2+r.n).toNat else 0 := by
  rw [realize_sum,single_sum_coeff]

theorem Meaning.re_coeff {r : Rect} (a : Meaning r) {i : ℕ} (hi : i < W)
    (hW : 2*r.k < W) (j : ℕ) :
    (a.re.coeff j).coeff i = r.val.re.poly.coeff (address i j) := by
  rw [←a.re_flat]
  symm
  exact coeff_unwrap hi (fun n => (a.re_box.rows n).trans_lt hW)

theorem Meaning.im_coeff {r : Rect} (a : Meaning r) {i : ℕ} (hi : i < W)
    (hW : 2*r.k < W) (j : ℕ) :
    (a.im.coeff j).coeff i = r.val.im.poly.coeff (address i j) := by
  rw [←a.im_flat]
  symm
  exact coeff_unwrap hi (fun n => (a.im_box.rows n).trans_lt hW)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
