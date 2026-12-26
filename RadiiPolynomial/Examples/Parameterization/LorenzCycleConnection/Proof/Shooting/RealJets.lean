import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowCoefficients

import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The Taylor array is an ordinary real polynomial, and its
differential residual has no coefficients below the retained order. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open scoped Polynomial
open Finset Polynomial

theorem stateJet_size {A : Type} (op : Arithmetic A) (h : A) (x : Fin 3→A) (d : ℕ) :
    (stateJet op h x d).size=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [stateJet,Array.size_push,ih]

theorem variationJet_size {A : Type} (op : Arithmetic A) (h : A) (c : ℕ→Fin 3→A)
    (j : Fin 3) (d : ℕ) : (variationalJet op h c j d).size=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [variationalJet,Array.size_push,ih]

theorem coeff_push_same {A : Type} (op : Arithmetic A) (u : Array (Fin 3→A)) (x : Fin 3→A)
    (i : Fin 3) : op.coeff (u.push x) u.size i = x i := by
  simp [Arithmetic.coeff]

theorem coeff_push_other {A : Type} (op : Arithmetic A) (u : Array (Fin 3→A)) (x : Fin 3→A)
    (k : ℕ) (hk : k≠u.size) (i : Fin 3) :
    op.coeff (u.push x) k i = op.coeff u k i := by
  simp [Arithmetic.coeff,Array.getElem?_push,hk]

theorem coeff_at_ge_size {A : Type} (op : Arithmetic A) (u : Array (Fin 3→A))
    (k : ℕ) (hk : u.size≤k) (i : Fin 3) :
    op.coeff u k i = op.const 0 := by
  simp [Arithmetic.coeff,Array.getElem?_eq_none hk]

theorem state_stable {A : Type} (op : Arithmetic A) (h : A) (x : Fin 3→A)
    (d m k : ℕ) (hm : m≤d) (hk : k≤m) (i : Fin 3) :
    op.coeff (stateJet op h x d) k i = op.coeff (stateJet op h x m) k i := by
  induction d with
  | zero => have h0 : m=0 := by omega
            subst m; rfl
  | succ d ih =>
    by_cases hd : m=d+1
    · subst m; rfl
    · rw [stateJet,coeff_push_other _ _ _ k (by rw [stateJet_size]; omega)]
      exact ih (by omega)

theorem variation_stable {A : Type} (op : Arithmetic A) (h : A) (c : ℕ→Fin 3→A) (j : Fin 3)
    (d m k : ℕ) (hm : m≤d) (hk : k≤m) (i : Fin 3) :
    op.coeff (variationalJet op h c j d) k i = op.coeff (variationalJet op h c j m) k i := by
  induction d with
  | zero => have h0 : m=0 := by omega
            subst m; rfl
  | succ d ih =>
    by_cases hd : m=d+1
    · subst m; rfl
    · rw [variationalJet,coeff_push_other _ _ _ k (by rw [variationJet_size]; omega)]
      exact ih (by omega)

theorem real_sum_eq (d : ℕ) (f : ℕ→ℝ) :
    realArithmetic.sum d f = ∑ k ∈ range d,f k := by
  rw [Arithmetic.sum]
  change ((List.range d).map f).foldr (·+·) ((0:ℚ):ℝ) = _
  rw [Rat.cast_zero,←List.sum_eq_foldr,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem real_convolution_eq (u v : ℕ→ℝ) (n : ℕ) :
    realArithmetic.convolution u v n = ∑ k ∈ range (n+1), u k * v (n-k) := by
  rw [Arithmetic.convolution,real_sum_eq]
  rfl

theorem fieldCoeff_congr {U V : ℕ → Spatial} (n : ℕ)
    (h : ∀ k≤n, ∀ i, U k i=V k i) (i : Fin 3) :
    fieldCoeff realArithmetic U n i=fieldCoeff realArithmetic V n i := by
  have hc (a b : Fin 3) :
      realArithmetic.convolution (fun k => U k a) (fun k => U k b) n =
        realArithmetic.convolution (fun k => V k a) (fun k => V k b) n := by
    simp only [real_convolution_eq]
    apply sum_congr rfl
    intro k hk
    rw [h k (by simpa only [mem_range,Nat.lt_succ_iff] using hk),h (n-k) (by omega)]
  fin_cases i <;> simp only [fieldCoeff, h n le_rfl,hc]

theorem variationCoeff_congr {C V W : ℕ → Spatial} (n : ℕ)
    (h : ∀ k≤n, ∀ i, V k i=W k i) (i : Fin 3) :
    variationCoeff realArithmetic C V n i=variationCoeff realArithmetic C W n i := by
  have hc (a b : Fin 3) :
      realArithmetic.convolution (fun k => C k a) (fun k => V k b) n =
        realArithmetic.convolution (fun k => C k a) (fun k => W k b) n := by
    simp only [real_convolution_eq]
    apply sum_congr rfl
    intro k _
    rw [h (n-k) (by omega)]
  fin_cases i <;> simp only [variationCoeff,h n le_rfl,hc]

theorem state_recurrence (h : ℝ) (x : Spatial) (d n : ℕ) (hn : n<d) (i : Fin 3) :
    realArithmetic.coeff (stateJet realArithmetic h x d) (n+1) i * (n+1:ℝ) =
      h*fieldCoeff realArithmetic (realArithmetic.coeff (stateJet realArithmetic h x d)) n i := by
  rw [state_stable _ _ _ d (n+1) (n+1) (by omega) le_rfl,stateJet]
  have he : (stateJet realArithmetic h x n).size=n+1 := stateJet_size _ _ _ _
  rw [←he]
  rw [coeff_push_same]
  have hF := fieldCoeff_congr n
    (fun k hk j => state_stable realArithmetic h x d n k hn.le hk j) i
  rw [hF]
  change h * ((1/((n:ℚ)+1):ℚ):ℝ) * _ * ((n:ℝ)+1) = _
  push_cast
  field_simp

theorem variation_recurrence (h : ℝ) (c : ℕ→Spatial) (j : Fin 3) (d n : ℕ) (hn : n<d) (i : Fin 3) :
    realArithmetic.coeff (variationalJet realArithmetic h c j d) (n+1) i * (n+1:ℝ) =
      h*variationCoeff realArithmetic c (realArithmetic.coeff (variationalJet realArithmetic h c j d)) n i := by
  rw [variation_stable _ _ _ _ d (n+1) (n+1) (by omega) le_rfl,variationalJet]
  have he : (variationalJet realArithmetic h c j n).size=n+1 := variationJet_size _ _ _ _ _
  rw [←he]
  rw [coeff_push_same]
  have hF := variationCoeff_congr (C:=c) n
    (fun k hk i => variation_stable realArithmetic h c j d n k hn.le hk i) i
  rw [hF]
  change h * ((1/((n:ℚ)+1):ℚ):ℝ) * _ * ((n:ℝ)+1) = _
  push_cast
  field_simp

def jetPoly (u : Array Spatial) (i : Fin 3) : ℝ[X] :=
  ∑ k ∈ range u.size, monomial k (realArithmetic.coeff u k i)

@[simp] theorem jetPoly_coeff (u : Array Spatial) (i : Fin 3) (n : ℕ) :
    (jetPoly u i).coeff n = realArithmetic.coeff u n i := by
  simp only [jetPoly,finsetSum_coeff,coeff_monomial_apply,sum_ite_eq,mem_range]
  by_cases h : n<u.size
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,coeff_at_ge_size _ _ _ (by omega)]
    simp [realArithmetic]

def lorenzPoly (p : Fin 3→ℝ[X]) : Fin 3→ℝ[X] :=
  ![C 10*(p 1-p 0), C 28*p 0 - p 1 - p 0*p 2, p 0*p 1-C (8/3)*p 2]

def variationPoly (c p : Fin 3→ℝ[X]) : Fin 3→ℝ[X] :=
  ![C 10*(p 1-p 0), C 28*p 0 - p 1 - c 2*p 0 - c 0*p 2,
    c 1*p 0+c 0*p 1-C (8/3)*p 2]

theorem lorenzPoly_eval (p : Fin 3→ℝ[X]) (t : ℝ) (i : Fin 3) :
    (lorenzPoly p i).eval t = lorenz (fun j => (p j).eval t) i := by
  fin_cases i
  · change (lorenzPoly p 0).eval t = lorenz (fun j => (p j).eval t) 0
    simp [lorenzPoly,lorenz]
  · change (lorenzPoly p 1).eval t = lorenz (fun j => (p j).eval t) 1
    simp [lorenzPoly,lorenz]
    ring
  · change (lorenzPoly p 2).eval t = lorenz (fun j => (p j).eval t) 2
    simp [lorenzPoly,lorenz]

private theorem prod_coeff (u v : ℝ[X]) (n : ℕ) :
    (u*v).coeff n = realArithmetic.convolution u.coeff v.coeff n := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,real_convolution_eq]

theorem lorenzPoly_coeff (p : Fin 3→ℝ[X]) (n : ℕ) (i : Fin 3) :
    (lorenzPoly p i).coeff n = fieldCoeff realArithmetic (fun k j => (p j).coeff k) n i := by
  let X := fun k j => (p j).coeff k
  fin_cases i
  · change (lorenzPoly p 0).coeff n=fieldCoeff realArithmetic X n 0
    simp [lorenzPoly,fieldCoeff,realArithmetic,X]
  · change (lorenzPoly p 1).coeff n=fieldCoeff realArithmetic X n 1
    simp [lorenzPoly,fieldCoeff,prod_coeff,realArithmetic,X]
  · change (lorenzPoly p 2).coeff n=fieldCoeff realArithmetic X n 2
    simp [lorenzPoly,fieldCoeff,prod_coeff,realArithmetic,X]

theorem variationPoly_coeff (p c : Fin 3→ℝ[X]) (n : ℕ) (i : Fin 3) :
    (variationPoly c p i).coeff n = variationCoeff realArithmetic
      (fun k j => (c j).coeff k) (fun k j => (p j).coeff k) n i := by
  let X := fun k j => (p j).coeff k
  let Y := fun k j => (c j).coeff k
  fin_cases i
  · change (variationPoly c p 0).coeff n=variationCoeff realArithmetic Y X n 0
    simp [variationPoly,variationCoeff,realArithmetic,X,Y]
  · change (variationPoly c p 1).coeff n=variationCoeff realArithmetic Y X n 1
    simp [variationPoly,variationCoeff,prod_coeff,realArithmetic,X,Y]
  · change (variationPoly c p 2).coeff n=variationCoeff realArithmetic Y X n 2
    simp [variationPoly,variationCoeff,prod_coeff,realArithmetic,X,Y]

theorem stateResidual_low (h : ℝ) (x : Spatial) (d n : ℕ) (hn : n<d) (i : Fin 3) :
    ((jetPoly (stateJet realArithmetic h x d) i).derivative -
      C h * lorenzPoly (jetPoly (stateJet realArithmetic h x d)) i).coeff n=0 := by
  rw [coeff_sub,coeff_C_mul,coeff_derivative,lorenzPoly_coeff,jetPoly_coeff]
  simp only [jetPoly_coeff]
  rw [state_recurrence h x d n hn i,sub_self]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
