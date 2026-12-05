import RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation

/-!
# Finite descriptions on a finite set of marks

Supply rational product columns and one distinguished unit index.
The recipe uses the full index type for input and output, so it needs
neither a monoid structure on the indices nor a degree cutoff.
-/

namespace RadiiPolynomial.FiniteTable

open MvPolyBridge.CompPoly

variable {I : Type*} [Fintype I]

/-- Interpret the full finite row with its marked atoms. -/
def decode {A : Type*} [AddCommGroup A] [Module ℝ A] (atom : I → A) (a : I → ℚ) : A :=
  FiniteSynthesis.eval atom Finset.univ a

/-- Executable arithmetic on the whole finite table. -/
def ops [DecidableEq I] (unitIndex : I) (column : I → I → I → ℚ) : Ops (I → ℚ) where
  constant q k := if k = unitIndex then q else 0
  add a b k := a k + b k
  sub a b k := a k - b k
  mul a b k := ∑ i, ∑ j, (a i * b j) * column i j k
  neg a k := -a k
  scale q a k := q * a k

/-- The actual unit and atom products imply all the exact decoder laws. -/
theorem exactDecoder [DecidableEq I] {A : Type*} [CommRing A] [Algebra ℝ A]
    (atom : I → A) (unitIndex : I) {column : I → I → I → ℚ} (hunit : atom unitIndex = 1)
    (hcolumn : ∀ i j, atom i * atom j = decode atom (column i j)) :
    ExactDecoder (ops unitIndex column) (decode atom) where
  constant q := by
    change (∑ k, ((if k = unitIndex then q else 0 : ℚ) : ℝ) • atom k) =
      algebraMap ℝ A (q : ℝ)
    rw [Finset.sum_eq_single unitIndex]
    · simp [hunit, Algebra.smul_def]
    · intro k _ hk
      simp [hk]
    · simp
  add a b := by
    simp [ops, decode, FiniteSynthesis.eval, add_smul, Finset.sum_add_distrib]
  sub a b := FiniteSynthesis.eval_sub atom Finset.univ a b
  mul a b := FiniteSynthesis.eval_product atom Finset.univ Finset.univ Finset.univ a b column
    (fun i _ j _ => hcolumn i j)
  neg a := by
    simp [ops, decode, FiniteSynthesis.eval, neg_smul]
  scale q a := FiniteSynthesis.eval_smul atom Finset.univ q a

end RadiiPolynomial.FiniteTable
