import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadBudget
import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.PackedPolynomial Polynomial Finset
open scoped Polynomial BigOperators

/-- At a fixed packing base, an independent integer coefficient table is
validated by the same polynomial identity used in the continuation example. -/
def rowDifference (left right answer : Array ℤ) (depth : ℕ) : Expr :=
  ((table left 0 depth).mul (table right 0 depth)).add
    ((Expr.const (-1)).mul (table answer 0 depth))

def checkedRow (a b c : Array ℤ) (depth bits : ℕ) : Bool :=
  let e:=rowDifference a b c depth
  decide (e.sizeBound < (2:ℤ)^bits ∧ e.packed bits = 0)

def entry (a : Array ℤ) (depth k : ℕ) :=
  if k<2^depth then a[k]?.getD 0 else 0

theorem row_coeff_identity (a b c : Array ℤ) (depth bits : ℕ) (h : checkedRow a b c depth bits=true) (n : ℕ) :
    entry c depth n = ∑ k ∈ range (n+1), entry a depth k * entry b depth (n-k) := by
  obtain ⟨hr,hz⟩ := of_decide_eq_true h
  have eq := (rowDifference a b c depth).zero_of_check bits hr hz
  change (table a 0 depth).poly*(table b 0 depth).poly +
    C (-1) * (table c 0 depth).poly = 0 at eq
  have hm : (table c 0 depth).poly=(table a 0 depth).poly*(table b 0 depth).poly := by
    simp only [map_neg,map_one,neg_one_mul] at eq
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using eq)).symm
  have ce := congrArg (fun p : ℤ[X] => p.coeff n) hm
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,table_coeff,zero_add] at ce
  exact ce

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
