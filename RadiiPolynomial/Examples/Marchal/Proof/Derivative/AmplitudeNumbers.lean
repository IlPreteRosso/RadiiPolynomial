import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridNumbers
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Polynomial.Roots

/-! Exact Bernstein positivity for the endpoint-subtracted amplitude
polynomial of the regenerated centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial
open scoped BigOperators

def amplitudeMonomialInt (m : Fin 21) : ℤ :=
  ∑ n : Fin 21,
    (if n.val=0 then (1:ℤ) else 2)*(chebMonomials[n.val]!)[m.val]!*(center 0 0 n.val).1

noncomputable def amplitudePolyQ : ℚ[X] :=
  ∑ m : Fin 21, C ((amplitudeMonomialInt m:ℚ)/(scaleNat:ℚ))*X^m.val

def amplitudeDividedPower (k : ℕ) : ℚ :=
  (2:ℚ)^k * ∑ m : Fin 21,
    if k+1≤m.val then
      (m.val.choose (k+1):ℚ)*(-1:ℚ)^(m.val-(k+1))*(amplitudeMonomialInt m:ℚ)/(scaleNat:ℚ)
    else 0

def amplitudeBernsteinCoeff (i : Fin 20) : ℚ :=
  ∑ k ∈ Finset.range (i.val+1),
    (i.val.choose k:ℚ)/((19:ℕ).choose k:ℚ)*amplitudeDividedPower k

noncomputable def amplitudeBernsteinQ : ℚ[X] :=
  ∑ i : Fin 20, C (amplitudeBernsteinCoeff i)*bernsteinPolynomial ℚ 19 i.val

theorem amplitudeBernstein_positive_check :
    ∀ i : Fin 20, (579/1000:ℚ)<amplitudeBernsteinCoeff i := by native_decide

def evalAmplitudeRat (s : ℚ) : ℚ :=
  ∑ m : Fin 21, ((amplitudeMonomialInt m:ℚ)/(scaleNat:ℚ))*s^m.val

def evalAmplitudeBernsteinRat (t : ℚ) : ℚ :=
  ∑ i : Fin 20, amplitudeBernsteinCoeff i*((19:ℕ).choose i.val:ℚ)*t^i.val*(1-t)^(19-i.val)

def amplitudeTestNode (m : Fin 21) : ℚ := (m.val:ℚ)/20

theorem amplitudeBernstein_distinct_nodes :
    ∀ m : Fin 21,
      evalAmplitudeRat (2*amplitudeTestNode m-1)-evalAmplitudeRat (-1)=
        2*amplitudeTestNode m*evalAmplitudeBernsteinRat (amplitudeTestNode m) := by native_decide

private theorem eval_amplitudePolyQ (s : ℚ) : amplitudePolyQ.eval s=evalAmplitudeRat s := by
  unfold amplitudePolyQ evalAmplitudeRat
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]

private theorem eval_amplitudeBernsteinQ (t : ℚ) :
    amplitudeBernsteinQ.eval t=evalAmplitudeBernsteinRat t := by
  unfold amplitudeBernsteinQ evalAmplitudeBernsteinRat
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp [bernsteinPolynomial, mul_assoc]

private theorem amplitudePoly_degree : amplitudePolyQ.natDegree ≤ 20 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt))

private theorem amplitudeBernsteinQ_degree : amplitudeBernsteinQ.natDegree ≤ 19 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold bernsteinPolynomial
  have h₁ : (1-X:ℚ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hP : ((1-X:ℚ[X])^(19-i.val)).natDegree ≤ 19-i.val :=
    (natDegree_pow_le_of_le _ h₁).trans_eq (Nat.mul_one _)
  let c : ℚ[X] := (Nat.choose 19 i.val : ℚ[X])
  have hS : (c * X^i.val).natDegree ≤ i.val := by
    refine natDegree_mul_le.trans ?_
    simp [c]
  exact natDegree_mul_le.trans ((Nat.add_le_add hS hP).trans (by have hi := i.isLt; omega))

theorem amplitudeBernstein_identity_check :
    amplitudePolyQ.comp (2*X-1)-C (amplitudePolyQ.eval (-1))=
      2*X*amplitudeBernsteinQ := by
  have hinj : Function.Injective amplitudeTestNode := by
    intro i j h
    apply Fin.ext
    have he : (i.val:ℚ)=(j.val:ℚ) := by
      unfold amplitudeTestNode at h
      linarith
    exact_mod_cast he
  have hX : (2*X:ℚ[X]).natDegree≤1 := natDegree_mul_le.trans (by simp)
  have hArg : (2*X-1:ℚ[X]).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le hX (by simp))
  have hL : (amplitudePolyQ.comp (2*X-1)-C (amplitudePolyQ.eval (-1))).natDegree≤20 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul amplitudePoly_degree hArg).trans_eq (by decide))
  have hR : (2*X*amplitudeBernsteinQ).natDegree≤20 :=
    natDegree_mul_le.trans ((Nat.add_le_add hX amplitudeBernsteinQ_degree).trans_eq (by decide))
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hinj ?_ ((max_le hL hR).trans_lt (by simp))
  intro i
  simpa only [eval_sub,eval_C,eval_comp,eval_mul,eval_X,eval_one,eval_ofNat,
    eval_amplitudePolyQ,eval_amplitudeBernsteinQ] using amplitudeBernstein_distinct_nodes i

end RadiiPolynomial.Examples.Marchal.Internal.Validation
