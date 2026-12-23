import RadiiPolynomial.Examples.IVP.Taylor.Example81.Certificate
import RadiiPolynomial.Applications.IVP.Taylor.Analytic

/-!
# Example 8.1 — Analytic uniqueness corollary (function-space side)

Function-space lift of `Certificate.lean`'s `main_theorem`. The unique
sequence-space zero `xTilde` becomes an analytic solution of
`ẋ = x(x-1), x(0) = 1/2` on `(-ν, ν)` with trajectory in
`closedBall 0 R_traj`. It is the only solution with this initial value.

The selected zero is `main_theorem.exists.choose`. Its coefficient rows are read
once; the same trajectory supplies the existence and uniqueness faces and is
consumed by `Analyticity.lean`.
-/

open Set Metric RadiiPolynomial MvPolyBridge IVP

noncomputable section

namespace Example81.Cert

open Example81

abbrev R_traj : ℝ := ‖(data.abar : XL1 ν_val L)‖ + (r_minus : ℝ)

/-- Canonical sequence-space zero from `main_theorem`. -/
def xTilde : XL1 ν_val L := main_theorem.exists.choose

private lemma xTilde_spec :
    xTilde ∈ Metric.closedBall (data.abar : XL1 ν_val L) (r_minus : ℝ) ∧
    data.G f x₀ xTilde = 0 :=
  main_theorem.exists.choose_spec

lemma xTilde_ball : xTilde ∈ Metric.closedBall (data.abar : XL1 ν_val L) (r_minus : ℝ) :=
  xTilde_spec.1

lemma xTilde_G_zero : data.G f x₀ xTilde = 0 := xTilde_spec.2

/-- The derivative and initial rows of the canonical coefficient witness. -/
theorem xTilde_rows : ∀ l n, ivpCoeffs f x₀ xTilde l n = 0 :=
  (returned_zero_iff_rows xTilde).mp xTilde_G_zero

/-- Canonical analytic solution `t ↦ (eval(xTilde l, t))_l`. -/
def x_analytic : ℝ → Fin L → ℝ := IVP.x_analytic xTilde

/-- **Existence**: `x_analytic` is a ball solution (`IsBallSolution`). -/
theorem x_analytic_isBallSolution :
    IVP.IsBallSolution (ν := ν_val) f_cpoly x₀ R_traj x_analytic :=
  IVP.x_analytic_isBallSolution_of_rows f_cpoly x₀
    (norm_le_of_mem_closedBall xTilde_ball) xTilde_rows

/-- **Pinning**: any solution with the initial value `x₀` equals `x_analytic` on `(-ν, ν)`. -/
theorem analytic_eq_canonical
    (g : ℝ → Fin L → ℝ) (h0 : g 0 = x₀)
    (hg : ∀ t ∈ Set.Ioo (-(ν_val : ℝ)) ν_val,
      HasDerivAt g (IVP.vectorField f_cpoly (g t)) t) :
    Set.EqOn g x_analytic (Set.Ioo (-(ν_val : ℝ)) ν_val) :=
  x_analytic_isBallSolution.eqOn h0 hg


/-- **Existence + uniqueness for Example 8.1** on `(-ν, ν)`: a ball solution, and any solution
with the initial value `x₀` equals it. -/
theorem analytic_existsUnique :
    ∃ u : ℝ → Fin L → ℝ,
      IVP.IsBallSolution (ν := ν_val) f_cpoly x₀ R_traj u ∧
      ∀ v : ℝ → Fin L → ℝ, v 0 = x₀ →
        (∀ t ∈ Set.Ioo (-(ν_val : ℝ)) ν_val,
          HasDerivAt v (IVP.vectorField f_cpoly (v t)) t) →
        Set.EqOn v u (Set.Ioo (-(ν_val : ℝ)) ν_val) :=
  ⟨x_analytic, x_analytic_isBallSolution, analytic_eq_canonical⟩

end Example81.Cert
