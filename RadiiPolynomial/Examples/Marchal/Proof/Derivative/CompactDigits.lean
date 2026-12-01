import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial
import Mathlib.Tactic.Linarith

/-! Recover the axiswise norm directly from a packed Laurent numerator with
a separately checked no-carry bound. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open Polynomial
open scoped Polynomial BigOperators

abbrev digitBits : ℕ := 160
def base : ℤ := 2^digitBits
def halfBase : ℤ := 2^(digitBits-1)

theorem base_pos : 0 < base := by unfold base; positivity
theorem base_double : base = 2*halfBase := by norm_num [base,halfBase]

def nextDigit (z : ℤ) : ℤ := (z+halfBase) >>> digitBits

def digitAbs (z : ℤ) : ℕ := (z - ((nextDigit z) <<< digitBits)).natAbs

def axisNorm : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, z => digitAbs z + axisNorm n (nextDigit z)

private theorem eval_split (p : ℤ[X]) :
    p.eval base = p.coeff 0+p.divX.eval base*base := by
  have h := congrArg (eval base) (divX_mul_X_add p)
  simpa only [eval_add,eval_mul,eval_X,eval_C,add_comm] using h.symm

theorem next_eval (p : ℤ[X]) (h : 2*|p.coeff 0|<base) :
    nextDigit (p.eval base) = p.divX.eval base := by
  have hl : 0 ≤ p.coeff 0+halfBase := by
    rw [base_double] at h
    have h₂ : |p.coeff 0|<halfBase := by omega
    have hb := (abs_lt.mp h₂).1
    omega
  have hu : p.coeff 0+halfBase<base := by
    rw [base_double] at h ⊢
    have h₂ : |p.coeff 0|<halfBase := by omega
    have hv := (abs_lt.mp h₂).2
    omega
  unfold nextDigit
  rw [Int.shiftRight_eq_div_pow]
  change (p.eval base+halfBase)/base=_
  rw [eval_split,show p.coeff 0+p.divX.eval base*base+halfBase =
    (p.coeff 0+halfBase)+p.divX.eval base*base by ring,
    Int.add_mul_ediv_right _ _ base_pos.ne',
    Int.ediv_eq_zero_of_lt hl hu, zero_add]

theorem digitAbs_eval (p : ℤ[X]) (h : 2*|p.coeff 0|<base) :
    digitAbs (p.eval base) = (p.coeff 0).natAbs := by
  unfold digitAbs
  rw [next_eval _ h,Int.shiftLeft_eq,eval_split]
  change (p.coeff 0+p.divX.eval base*base-p.divX.eval base*base).natAbs = _
  rw [add_sub_cancel_right]

theorem axisNorm_eval (n : ℕ) (p : ℤ[X]) (room : ∀ k, 2*|p.coeff k|<base) :
    axisNorm n (p.eval base) = ∑ k ∈ Finset.range n, (p.coeff k).natAbs := by
  induction n generalizing p with
  | zero => simp [axisNorm]
  | succ n ih =>
    have h : ∀ k, 2*|p.divX.coeff k|<base := by
      intro k
      rw [coeff_divX]
      exact room (k+1)
    rw [axisNorm,digitAbs_eval p (room 0),next_eval p (room 0),ih _ h,
      Finset.sum_range_succ']
    simp only [coeff_divX,add_comm]

open RadiiPolynomial.PackedPolynomial

theorem axisNorm_packed (e : Expr) (n : ℕ) (room : 2*e.sizeBound<base) :
    axisNorm n (e.packed digitBits) = ∑ k ∈ Finset.range n, (e.poly.coeff k).natAbs := by
  rw [← e.eval_eq digitBits]
  exact axisNorm_eval n e.poly (fun k =>
    (mul_le_mul_of_nonneg_left (e.coeff_le k) (by decide)).trans_lt room)

end RadiiPolynomial.Examples.Marchal.Internal.Validation
