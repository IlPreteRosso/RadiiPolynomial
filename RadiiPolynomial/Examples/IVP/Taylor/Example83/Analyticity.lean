import RadiiPolynomial.Examples.IVP.Taylor.Example83.Analytic
import RadiiPolynomial.Applications.IVP.Taylor.Analyticity

/-!
# Example 8.3 — actual analyticity of the certified canonical solution

`lorenz_analyticOnNhd`: the canonical Lorenz solution `Example83.Cert.x_analytic` of
`Analytic.lean` is not merely a power series centred at zero, it is `AnalyticOnNhd ℝ`
on the whole interval `(-ν, ν)`; `lorenz_analytic_existsUnique` attaches that
analyticity to the existence/uniqueness statement of `Analytic.lean`, among all
differentiable solutions with the initial value.

As in `Example81/Analyticity.lean`, the analyticity theorem is a one-line consumer of
the generic `IVP.analyticOnNhd_x_analytic`. The complex-time statements are in
`Example83/ComplexTime.lean`. The axiom set of these theorems is exactly that of
`Example83.Cert.main_theorem`.
-/

open Set Metric RadiiPolynomial MvPolyBridge IVP

noncomputable section

namespace Example83.Cert

open Example83

/-- The canonical solution of the Lorenz certificate is real analytic on `(-ν, ν)`. -/
theorem lorenz_analyticOnNhd :
    AnalyticOnNhd ℝ Example83.Cert.x_analytic
      (Set.Ioo (-(Example83.ν_val : ℝ)) Example83.ν_val) :=
  IVP.analyticOnNhd_x_analytic Example83.Cert.xTilde

/-- Analyticity is attached to the selected Lorenz solution, while uniqueness
compares it with every differentiable solution with the initial value. -/
theorem lorenz_analytic_existsUnique :
    ∃ u : ℝ → Fin Example83.L → ℝ,
      AnalyticOnNhd ℝ u (Set.Ioo (-(Example83.ν_val : ℝ)) Example83.ν_val) ∧
      IsBallSolution (ν := Example83.ν_val) Example83.f_cpoly Example83.x₀
        Example83.Cert.R_traj u ∧
      ∀ v : ℝ → Fin Example83.L → ℝ, v 0 = Example83.x₀ →
        (∀ t ∈ Set.Ioo (-(Example83.ν_val : ℝ)) Example83.ν_val,
          HasDerivAt v (IVP.vectorField Example83.f_cpoly (v t)) t) →
        Set.EqOn v u (Set.Ioo (-(Example83.ν_val : ℝ)) Example83.ν_val) :=
  ⟨Example83.Cert.x_analytic, lorenz_analyticOnNhd,
    Example83.Cert.x_analytic_isBallSolution, Example83.Cert.analytic_eq_canonical⟩

end Example83.Cert
