import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridNumbers
import Mathlib.RingTheory.Polynomial.Chebyshev

/-! The integer recurrence behind the distance grid reads the actual
Chebyshev monomial coefficients. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open Polynomial Polynomial.Chebyshev

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem nextCheb_at (a b : Array ℤ) (m : Fin 21) :
    (nextCheb a b)[m.val]! =
      (if 0<m.val then 2*a[m.val-1]! else 0)-b[m.val]! := by
  unfold nextCheb
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using m.isLt),Array.getElem_ofFn]

private theorem coeff_two_X_mul (a : ℤ[X]) (m : ℕ) :
    (2*X*a).coeff m = if 0<m then 2*a.coeff (m-1) else 0 := by
  rw [show (2:ℤ[X])*X*a=Polynomial.C 2*(X*a) by simp [map_ofNat,mul_assoc],
    coeff_C_mul]
  cases m with
  | zero => simp
  | succ m => simp [coeff_X_mul]

theorem chebPair_coeff (n : ℕ) (m : Fin 21) :
    (chebPair n).1[m.val]! = (T ℤ ((n:ℤ)+1)).coeff m.val ∧
      (chebPair n).2[m.val]! = (T ℤ (n:ℤ)).coeff m.val := by
  induction n generalizing m with
  | zero =>
    have h0 : (chebConstant[m.val]!:ℤ) = if m=0 then 1 else 0 := by
      unfold chebConstant
      rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using m.isLt),Array.getElem_ofFn]
    have h1 : (chebLinear[m.val]!:ℤ) = if m=1 then 1 else 0 := by
      unfold chebLinear
      rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using m.isLt),Array.getElem_ofFn]
    change chebLinear[m.val]! = (T ℤ 1).coeff m.val ∧
      chebConstant[m.val]! = (T ℤ 0).coeff m.val
    rw [h0,h1,T_zero,T_one,coeff_X,coeff_one]
    constructor
    · by_cases hm : m=1
      · subst m
        decide
      · have hv : m.val≠1 := fun he => hm (Fin.ext he)
        simp [hm,Ne.symm hv]
    · by_cases hm : m=0
      · subst m
        decide
      · have hv : m.val≠0 := fun he => hm (Fin.ext he)
        simp [hm,hv]
  | succ n ih =>
    have hn : (((n+1:ℕ):ℤ)+1)=(n:ℤ)+2 := by omega
    rw [chebPair,hn,T_add_two,coeff_sub,nextCheb_at,coeff_two_X_mul,(ih m).2]
    constructor
    · by_cases hm : 0<m.val
      · have hN : m.val-1<21 := by omega
        have hh := (ih ⟨m.val-1,hN⟩).1
        rw [ite_eq_left hm,ite_eq_left hm,hh]
      · rw [ite_eq_right hm,ite_eq_right hm]
    · have hh : ((n+1:ℕ):ℤ)=(n:ℤ)+1 := by omega
      rw [hh]
      exact (ih m).1

theorem chebMonomial_coeff (n m : Fin 21) :
    (chebMonomials[n.val]!)[m.val]! = (T ℤ (n.val:ℤ)).coeff m.val := by
  unfold chebMonomials
  have h : (Array.ofFn fun n : Fin 21 => (chebPair n.val).2)[n.val]! = (chebPair n.val).2 := by
    rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using n.isLt),Array.getElem_ofFn]
  rw [h]
  exact (chebPair_coeff n.val m).2

end RadiiPolynomial.Examples.Marchal.Internal.Validation
