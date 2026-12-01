import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesActions
import Mathlib.Algebra.MonoidAlgebra.Basic
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open scoped BigOperators
abbrev Kernel := AddMonoidAlgebra ℂ ℤ
abbrev SeriesOp := SeriesL2 →L[ℂ] SeriesL2

def shiftRep : Multiplicative ℤ →* SeriesOp where
  toFun r := translate r.toAdd
  map_one' := by ext x i;change x (i-0)=x i;simp
  map_mul' r s := by
    ext x i
    change x (i-(r.toAdd+s.toAdd))=x ((i-r.toAdd)-s.toAdd)
    rw [show i-(r.toAdd+s.toAdd)=(i-r.toAdd)-s.toAdd by omega]

def represent : Kernel →ₐ[ℂ] SeriesOp := AddMonoidAlgebra.lift ℂ SeriesOp ℤ shiftRep

def kernel (s : Finset ℤ) (c : ℤ → ℂ) : Kernel := ∑ r∈s, AddMonoidAlgebra.single r (c r)

theorem represent_kernel (s : Finset ℤ) (c : ℤ → ℂ) : represent (kernel s c)=multSeries s c := by
  unfold kernel multSeries
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [represent,AddMonoidAlgebra.lift_single]
  rfl

def kernelMass (p : Kernel) : ℝ := p.coeff.sum fun _ z => ‖z‖

theorem represent_norm (p : Kernel) : ‖represent p‖ ≤ kernelMass p := by
  rw [represent,AddMonoidAlgebra.lift_apply]
  change ‖∑ r∈p.coeff.support, p.coeff r • translate r‖≤ ∑ r∈p.coeff.support, ‖p.coeff r‖
  exact multSeries_norm p.coeff.support p.coeff

theorem coeff_kernel (s : Finset ℤ) (c : ℤ → ℂ) (i : ℤ) :
    (kernel s c).coeff i=if i∈s then c i else 0 := by
  classical
  simp [kernel,AddMonoidAlgebra.coeff_single,Finset.sum_apply,-LaurentPolynomial.single_eq_C_mul_T,Finsupp.single_apply]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
