import RadiiPolynomial.Examples.Marchal.Proof.Archive.CenterOperands
import RadiiPolynomial.Examples.Marchal.Proof.Family.SymmetrySpace
import Mathlib.Data.Int.Interval

/-! The marked coefficient centre, read from the archived dyadic inputs. -/
namespace RadiiPolynomial.Examples.Marchal.CenterInput

open RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal.Internal.PackedGamma RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open scoped BigOperators

noncomputable section

/-- The three scalar lanes are at time mode zero. The other lanes read
the positive time coefficients and apply the prescribed real/imaginary parity. -/
def pair (j : ℕ) (k n : ℤ) : ℤ × ℤ :=
  if j < 3 then
    if k = 0 then (snap (interval (j+1) n), snap (interval (j+1) n true)) else (0,0)
  else
    let i := 4+141*(j-3)+70+k.natAbs
    let re := if j = 4 ∨ j = 6 ∨ j = 8 then 0 else snap (interval i n)
    let im := if j = 3 ∨ j = 5 ∨ j = 7 then 0 else snap (interval i n true)
    (re, if k < 0 then -im else im)

def grid : Finset (ℤ × ℤ) :=
  (Finset.Icc (-70 : ℤ) 70).product (Finset.Icc (-20 : ℤ) 20)

def atomValue (i : Fin 10) (p : ℤ × ℤ) : ℂ :=
  (((2^80 : ℕ) : ℂ))⁻¹ *
    ((pair i.val p.1 p.2).1 + Complex.I * ((pair i.val p.1 p.2).2 : ℂ))

def lane (i : Fin 10) : Family :=
  ∑ p ∈ grid, single p (atomValue i p)

theorem lane_coeff (i : Fin 10) (p : ℤ × ℤ) :
    toRealSeq (lane i) p = if p ∈ grid then atomValue i p else 0 := by
  rw [lane, toRealSeq_finset_sum]
  simp only [toRealSeq_single, Finset.sum_ite_eq]

def ambient : Ambient := WithLp.toLp 1 lane

end
end RadiiPolynomial.Examples.Marchal.CenterInput
