import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Certified packed integer polynomial identities

Evaluation at a sufficiently large power of two detects a zero polynomial when
the coefficients satisfy a proved size bound. The expression checker and the
balanced table constructor permit an exact finite convolution to use one
integer product. -/
namespace RadiiPolynomial.PackedPolynomial
open Polynomial Finset
open scoped Polynomial

theorem zero_of_packed_zero (p : ℤ[X]) (B : ℤ)
    (small : ∀ k, |p.coeff k| < B) (he : p.eval B = 0) : p = 0 := by
  have hB : 0 < B := (abs_nonneg _).trans_lt (small 0)
  by_cases h : p = 0
  · exact h
  have hx := congrArg (Polynomial.eval B) (divX_mul_X_add p)
  simp only [eval_add,eval_mul,eval_X,eval_C,he] at hx
  have hz : p.coeff 0 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ (small 0)
    exact ⟨-p.divX.eval B, by linarith only [hx, mul_comm B (p.divX.eval B), mul_neg B (p.divX.eval B)]⟩
  have hd : p.divX.eval B = 0 := by
    rw [hz,add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right hB.ne'
  have hs (k : ℕ) : |p.divX.coeff k| < B := by simpa only [coeff_divX] using small (k+1)
  have h0 := zero_of_packed_zero p.divX B hs hd
  simpa [h0,hz] using (divX_mul_X_add p).symm
termination_by p.degree
decreasing_by exact degree_divX_lt h

open Polynomial Finset
open scoped Polynomial

/-- Signed polynomial expressions. A shift multiplies by a nonnegative power of X.
Splitting an array into two halves yields a balanced tree of shifts and sums. -/
inductive Expr where
  | const (a : ℤ)
  | shift (places : ℕ) (x : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  deriving Inhabited

def Expr.packed (bits : ℕ) : Expr → ℤ
  | .const a => a
  | .shift k x => x.packed bits <<< (bits*k)
  | .add x y => x.packed bits + y.packed bits
  | .mul x y => x.packed bits * y.packed bits

noncomputable def Expr.poly : Expr → ℤ[X]
  | .const a => C a
  | .shift k x => x.poly * X^k
  | .add x y => x.poly + y.poly
  | .mul x y => x.poly * y.poly

def Expr.degreeBound : Expr → ℕ
  | .const _ => 0
  | .shift k x => x.degreeBound+k
  | .add x y => max x.degreeBound y.degreeBound
  | .mul x y => x.degreeBound+y.degreeBound

def Expr.sizeBound : Expr → ℤ
  | .const a => |a|
  | .shift _ x => x.sizeBound
  | .add x y => x.sizeBound + y.sizeBound
  | .mul x y => ((x.degreeBound+y.degreeBound+1:ℕ):ℤ)*x.sizeBound*y.sizeBound

theorem Expr.size_nonneg (x : Expr) : 0 ≤ x.sizeBound := by
  induction x <;> simp only [sizeBound] <;> first | assumption | positivity

theorem Expr.degree_le (x : Expr) : x.poly.natDegree ≤ x.degreeBound := by
  induction x with
  | const a => simp [degreeBound,poly]
  | shift k x h =>
    simpa [degreeBound,poly] using (le_trans (natDegree_mul_le (p:=x.poly) (q:=X^k))
      (Nat.add_le_add h (le_of_eq (natDegree_X_pow k))))
  | add x y hx hy => exact (natDegree_add_le _ _).trans (max_le_max hx hy)
  | mul x y hx hy => exact natDegree_mul_le.trans (Nat.add_le_add hx hy)

theorem Expr.coeff_le (x : Expr) (k : ℕ) : |x.poly.coeff k| ≤ x.sizeBound := by
  induction x generalizing k with
  | const a =>
    change |(C a).coeff k| ≤ |a|
    rw [coeff_C]
    split <;> simp_all
  | shift n x h =>
    simp only [poly,coeff_mul_X_pow',sizeBound]
    split
    · apply h
    · simpa using x.size_nonneg
  | add x y hx hy => exact (le_trans (by simp [poly,abs_add_le]) (add_le_add (hx k) (hy k)))
  | mul x y hx hy =>
    change |(x.poly*y.poly).coeff k| ≤ _
    by_cases hk : k ≤ x.degreeBound+y.degreeBound
    · rw [coeff_mul]
      calc
        _ ≤ ∑ z ∈ Finset.antidiagonal k, |x.poly.coeff z.1*y.poly.coeff z.2| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ Finset.antidiagonal k, x.sizeBound*y.sizeBound := by
          apply Finset.sum_le_sum
          intro z _
          rw [abs_mul]
          exact mul_le_mul (hx _) (hy _) (abs_nonneg _) x.size_nonneg
        _ = (k+1:ℕ)*(x.sizeBound*y.sizeBound) := by simp
        _ ≤ _ := by
          rw [sizeBound,mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg x.size_nonneg y.size_nonneg)
          exact_mod_cast Nat.add_le_add_right hk 1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
          (Nat.add_le_add x.degree_le y.degree_le)) (lt_of_not_ge hk)),abs_zero]
      exact (Expr.mul x y).size_nonneg

theorem Expr.eval_eq (x : Expr) (bits : ℕ) : x.poly.eval ((2:ℤ)^bits) = x.packed bits := by
  induction x with
  | const a => simp [poly,packed]
  | shift n x h => simp only [poly,eval_mul,eval_pow,eval_X,h,packed,Int.shiftLeft_eq,pow_mul]
  | add _ _ a b => simp [poly,packed,a,b]
  | mul _ _ a b => simp [poly,packed,a,b]

theorem Expr.zero_of_check (x : Expr) (bits : ℕ)
    (room : x.sizeBound < (2:ℤ)^bits) (check : x.packed bits = 0) : x.poly=0 :=
  zero_of_packed_zero x.poly _ (fun i => (x.coeff_le i).trans_lt room)
    ((x.eval_eq bits).trans check)

def table (a : Array ℤ) (offset : ℕ) : ℕ → Expr
  | 0 => .const (a[offset]?.getD 0)
  | depth+1 => .add (table a offset depth)
      (.shift (2^depth) (table a (offset+2^depth) depth))
termination_by depth => depth

open Polynomial
open scoped Polynomial

/-- A balanced packed tree represents exactly the specified finite array slice. -/
theorem table_coeff (a : Array ℤ) (offset depth n : ℕ) :
    (table a offset depth).poly.coeff n =
      if n < 2^depth then a[offset+n]?.getD 0 else 0 := by
  induction depth generalizing offset n with
  | zero =>
    rw [table,Expr.poly,coeff_C]
    cases n <;> simp
  | succ d ih =>
    simp only [table,Expr.poly,coeff_add,coeff_mul_X_pow',ih,pow_succ]
    by_cases hlo : n < 2^d
    · have htotal : n < 2^d*2 := by omega
      simp [hlo,not_le_of_gt hlo,htotal]
    · have hle : 2^d ≤ n := by omega
      have heq : offset+2^d+(n-2^d)=offset+n := by omega
      have hiff : n-2^d < 2^d ↔ n < 2^d*2 := by omega
      simp [hlo,hle,heq,hiff]

end RadiiPolynomial.PackedPolynomial
