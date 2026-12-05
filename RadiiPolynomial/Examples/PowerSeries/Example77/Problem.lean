import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray

/-! # The equation of Example 7.7

The forcing is the exact two-term polynomial with coefficients λ₀ and 1.
This file describes the equation independently of its numerical return.
-/
open RadiiPolynomial
noncomputable section
namespace Example77
variable {ν : PosReal}

def sq (a : l1Weighted ν) : l1Weighted ν := a * a

def F_sub_const (c : l1Weighted ν) (a : l1Weighted ν) : l1Weighted ν := sq a - c

def c (lam0 : ℝ) : l1Weighted ν := l1Weighted.ofArray #[lam0, 1]

def F (lam0 : ℝ) (a : l1Weighted ν) : l1Weighted ν := F_sub_const (c lam0) a

end Example77
