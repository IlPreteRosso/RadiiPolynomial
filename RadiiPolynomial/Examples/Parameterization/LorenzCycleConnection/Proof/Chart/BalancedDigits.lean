import Mathlib.Algebra.Polynomial.Inductions

/-! Signed digit extraction for an exact packed polynomial product. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed
open Polynomial
open scoped Polynomial

def digit (B z : ℤ) : ℤ := (z+B/2)%B-(B/2)
def rest (B z : ℤ) : ℤ := (z-digit B z)/B

def digits (B z : ℤ) : ℕ → List ℤ
  | 0 => []
  | m+1 => digit B z :: digits B (rest B z) m

private theorem eval_divX (p : ℤ[X]) (B : ℤ) :
    p.eval B=p.coeff 0+B*(p.divX.eval B) := by
  have h := congrArg (Polynomial.eval B) (divX_mul_X_add p)
  simp only [eval_add,eval_mul,eval_X,eval_C] at h
  rw [←h]
  ring

private theorem digit_once (B z a R : ℤ) (h : z=a+B*R) (ha : -(B/2) ≤ a) (hb : a<B-(B/2)) :
    digit B z=a := by
  unfold digit
  rw [h,show a+B*R+B/2=(a+B/2)+B*R by ring,Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by omega : 0≤a+B/2) (by omega : a+B/2<B)]
  ring

theorem digits_of_eval (B : ℤ) (hB : 0<B) (p : ℤ[X])
    (hb : ∀ k, -(B/2)≤p.coeff k ∧ p.coeff k<B-(B/2))
    (len n : ℕ) (hn : n<len) :
    (digits B (p.eval B) len)[n]? = some (p.coeff n) := by
  induction n generalizing len p with
  | zero =>
    cases len with
    | zero => omega
    | succ m =>
      simp only [digits,List.getElem?_cons_zero]
      exact congrArg some (digit_once B _ _ _ (eval_divX p B) (hb 0).1 (hb 0).2)
  | succ n ih =>
    cases len with
    | zero => omega
    | succ m =>
      have hd : digit B (p.eval B)=p.coeff 0 :=
        digit_once B _ _ _ (eval_divX p B) (hb 0).1 (hb 0).2
      have he : rest B (p.eval B)=p.divX.eval B := by
        rw [rest,hd,eval_divX]
        rw [show p.coeff 0+B*p.divX.eval B-p.coeff 0=B*p.divX.eval B by ring]
        exact Int.mul_ediv_cancel_left _ hB.ne'
      simp only [digits,List.getElem?_cons_succ,he]
      have hnew (k : ℕ) : -(B/2)≤p.divX.coeff k ∧ p.divX.coeff k<B-(B/2) := by
        simpa only [coeff_divX] using hb (k+1)
      simpa only [coeff_divX] using ih p.divX hnew m (by omega)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed
