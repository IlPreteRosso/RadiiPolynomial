import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailBound
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesPreconditioner
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

theorem represented_basis (C : Kernel) (j i : ℤ) : represent C (basisMode j) i=C.coeff (i-j) := by
  have eq : represent C=multSeries C.coeff.support C.coeff := by
    rw [represent,AddMonoidAlgebra.lift_apply];rfl
  rw [eq,multSeries_coeff]
  simp only [basisMode_coeff,mul_ite,mul_one,mul_zero]
  have cond (r : ℤ) : i-r=j ↔ r=i-j := by omega
  by_cases h : C.coeff (i-j)=0 <;> simp [cond,Finsupp.mem_support_iff,h]

theorem factor_basis (a : ℝ) (ha : 0≤a) (e : ℤ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : ∀ j, |1/e j|≤L) (k : Power) (j : ℤ) :
    factorOp a ha e L hL hg k (basisMode j)=(factor k a e j:ℂ) • basisMode j := by
  ext i
  change (factor k a e i:ℂ)*basisMode j i=(factor k a e j:ℂ)*basisMode j i
  by_cases h:i=j <;> simp [basisMode_coeff,h]

theorem weighted_single_column (W : Kernel) (s : Finset ℤ) (u : ℤ → ℂ) (a : ℝ) (ha : 0≤a)
    (e : ℤ → ℝ) (L : ℝ) (hL : 0≤L) (hg : ∀ j, |1/e j|≤L) (j i : ℤ) :
    represent W (seriesDerivative s u a ha e L hL hg (basisMode j)) i =
      W.coeff (i-j) + 2*(
        (factor .zero a e j:ℂ)*(composedMoment W s u .zero).coeff (i-j)+
        (factor .one a e j:ℂ)*(composedMoment W s u .one).coeff (i-j)+
        (factor .two a e j:ℂ)*(composedMoment W s u .two).coeff (i-j)) := by
  simp only [split_derivative,add_apply,smul_apply,ContinuousLinearMap.id_apply,map_add,map_smul,
    represented_moment,factor_basis,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,represented_basis]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
