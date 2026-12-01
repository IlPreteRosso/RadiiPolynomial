import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.BalancedDigits

import Mathlib.Algebra.Polynomial.Degree.Operations

import Mathlib.Data.Finset.NatAntidiagonal

/-! Polynomial interpretation of finite row lists in the packed
homological inverse check. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed
open Polynomial Finset
open scoped Polynomial

noncomputable def listPoly (l : List ℤ) : ℤ[X] :=
  l.foldr (fun a p=>C a+X*p) 0

theorem coeff_listPoly (l : List ℤ) (n : ℕ) :
    (listPoly l).coeff n=l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => simp [listPoly]
  | cons a l ih =>
    cases n with
    | zero => simp [listPoly]
    | succ k =>
      simp only [listPoly,List.foldr_cons,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,
        List.getElem?_cons_succ]
      exact ih k

theorem coeff_listPoly_zero {l : List ℤ} {n : ℕ} (h : l.length≤n) :
    (listPoly l).coeff n=0 := by
  rw [coeff_listPoly,List.getElem?_eq_none h]
  rfl

theorem coeff_listPoly_bound {l : List ℤ} {C : ℤ} (hC : 0≤C) (h : ∀ a∈l, |a|≤C) (n : ℕ) :
    |(listPoly l).coeff n|≤C := by
  rw [coeff_listPoly]
  cases he : l[n]? with
  | none => simpa only [Option.getD_none,abs_zero] using hC
  | some x => exact h x (List.mem_of_getElem? he)

theorem coeff_prod_bound {l m : List ℤ} {L M : ℕ} {C D : ℤ}
    (hl : l.length≤L) (hm : m.length≤M)
    (hC : 0≤C) (hD : 0≤D)
    (ha : ∀ a∈l, |a|≤C) (hb : ∀ b∈m, |b|≤D) (n : ℕ) :
    |(listPoly l*listPoly m).coeff n|≤((L+M+1:ℕ):ℤ)*C*D := by
  rw [Polynomial.coeff_mul]
  by_cases hn : n≤L+M
  · calc
      _ ≤ ∑ p ∈ antidiagonal n, |(listPoly l).coeff p.1*(listPoly m).coeff p.2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ antidiagonal n, C*D := by
        apply Finset.sum_le_sum
        intro p hp
        rw [abs_mul]
        exact mul_le_mul (coeff_listPoly_bound hC ha _) (coeff_listPoly_bound hD hb _)
          (abs_nonneg _) hC
      _ = ((n+1:ℕ):ℤ)*C*D := by
        rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := by
        gcongr
  · have he : (∑ p ∈ antidiagonal n, (listPoly l).coeff p.1*(listPoly m).coeff p.2)=0 := by
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ h
      have hh := Finset.mem_antidiagonal.mp h
      by_cases h' : l.length≤i
      · rw [coeff_listPoly_zero h',zero_mul]
      · rw [coeff_listPoly_zero (by omega : m.length≤j),mul_zero]
    rw [he,abs_zero]
    positivity

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed
