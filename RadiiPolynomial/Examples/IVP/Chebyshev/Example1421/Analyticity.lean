import RadiiPolynomial.Examples.IVP.Chebyshev.Example1421.Analytic
import RadiiPolynomial.Applications.IVP.Chebyshev.Analyticity

/-!
# Example 14.2.1 — the certified solution is analytic across the endpoints

The same trajectory used for all three ball-solution faces is analytic
on a neighbourhood of every point of `[-1, 1]`, including the endpoints.
Uniqueness is still tested against the original `IsSolution` class.
-/

open Metric Set RadiiPolynomial ChebyshevIVP Example1421
open scoped Topology

noncomputable section

namespace Example1421.Cert

/-- The existing radius-one certificate has an analytic canonical solution,
with uniqueness against the original, weaker class of competitors. -/
theorem analytic_solution_existsUnique_radius_one :
    ∃ g : ℝ → Fin Example1421.L → ℝ,
      AnalyticOnNhd ℝ g (Set.Icc (-1 : ℝ) 1) ∧
      ChebyshevIVP.IsSolution (IVP.vectorField Example1421.f_cpoly) Example1421.p₀ 1 g ∧
      ∀ g' : ℝ → Fin Example1421.L → ℝ,
        ChebyshevIVP.IsSolution (IVP.vectorField Example1421.f_cpoly) Example1421.p₀ 1 g' →
          Set.EqOn g' g (Set.Icc (-1 : ℝ) 1) :=
  ⟨canonicalTrajectory,
    analyticOnNhd_x_sol (lt_of_lt_of_le one_lt_two Example1421.two_le_ν_val) _,
    canonical_solution R_traj_contractive_le_one⟩

end Example1421.Cert
