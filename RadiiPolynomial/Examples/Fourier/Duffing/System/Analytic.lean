import RadiiPolynomial.Examples.Fourier.Duffing.System.Face
import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Analytic
import RadiiPolynomial.Applications.Fourier.SystemTransfer

/-!
# The first-order Duffing system as periodic functions

The two components of the certified Fourier zero represent the displacement and
its derivative divided by 11. Applying the first-order transfer to the matrix
symbol gives the two differential equations. The coefficient identity
`Face.xSys_fst` identifies the displacement with the existing scalar solution.
-/

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier
open FourierDuffing.Polynomial (summable_norm_coeff_X)
open FourierDuffing.System.Certificate FourierDuffing.System.Face

noncomputable section

namespace FourierDuffing.System

/-- The Fourier series of component `j` of the certified first-order system zero. -/
def solution (j : Fin 2) : ℝ → ℂ := realization (coeff (xSys j))

private def c₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0,-11;4,11/10]
private def c₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,11]

private theorem symbol_eq : μs = SystemTransfer.symbol2 c₀ c₁ 0 := by
  funext n
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [μs, SystemTransfer.symbol2_apply, c₀, c₁, Numbers.lam] <;> ring

private theorem forcing_cos (t : ℝ) : realization (coeff (gsys 1)) t = Real.cos t := by
  change realization (coeff Polynomial.Certificate.g) t = _
  have hc : coeff Polynomial.Certificate.g = cosCoeff := by
    funext n
    rw [Polynomial.Certificate.g_eq_forcing, Duffing.coeff_forcing, cosCoeff]
    push_cast
    rfl
  rw [hc, realization_cosCoeff]

/-- The real displacement and scaled velocity of the certified system are represented
by differentiable, `2π`-periodic Fourier series. They satisfy the first-order
equations at every time and equal the scalar Duffing solution and its derivative
divided by 11. -/
theorem certified_system_solution :
    (∀ j, Function.Periodic (solution j) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (solution j)) ∧
    (∀ t, deriv (solution 0) t = 11 * solution 1 t ∧
      11 * deriv (solution 1) t + (11/10) * solution 1 t +
        4 * solution 0 t - (solution 0 t)^2 = Real.cos t) ∧
    (∀ t, solution 0 t = (Polynomial.solution t : ℂ) ∧
      solution 1 t = ((deriv Polynomial.solution t : ℝ) : ℂ) / 11) := by
  have hzero := xSys_zero
  change PolynomialSystem.rawF μs fsys gsys xSys = 0 at hzero
  rw [symbol_eq] at hzero
  obtain ⟨hp, hd, he⟩ := SystemTransfer.system_transfer_first c₀ c₁
    (by norm_num [c₁, Matrix.det_fin_two]) fsys
    (fun j => summable_norm_coeff_X (xSys j))
    (fun j => summable_norm_coeff_X (gsys j))
    (fun l n => congrFun (congrFun hzero l) n)
  have eqs (t : ℝ) : deriv (solution 0) t = 11 * solution 1 t ∧
      11 * deriv (solution 1) t + (11/10) * solution 1 t +
        4 * solution 0 t - (solution 0 t)^2 = Real.cos t := by
    have e0 := he 0 t
    have e1 := he 1 t
    rw [forcing_cos] at e1
    have hg0 : realization (coeff (gsys 0)) t = 0 := by simp [gsys, realization]
    rw [hg0] at e0
    simp [Fin.sum_univ_two, c₀, c₁, fsys, MvPolyBridge.CompPoly.evalBanach] at e0 e1
    constructor
    · unfold solution
      linear_combination e0
    · unfold solution
      rw [Complex.ofReal_cos]
      linear_combination e1
  obtain ⟨_, _, _, han, _, hsum, _⟩ := Polynomial.certified_analytic_solution
  have hdisp : solution 0 = fun t => (Polynomial.solution t : ℂ) := by
    funext t
    simpa [solution, xSys_fst] using (hsum t).symm
  refine ⟨hp, hd, eqs, fun t => ⟨congrFun hdisp t, ?_⟩⟩
  have ht := ((han t (Set.mem_univ t)).differentiableAt).hasDerivAt
  have hderiv : deriv (solution 0) t = ((deriv Polynomial.solution t : ℝ) : ℂ) := by
    rw [hdisp]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [← hderiv, (eqs t).1]
  ring

end FourierDuffing.System
