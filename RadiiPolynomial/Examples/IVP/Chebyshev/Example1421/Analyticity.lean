import RadiiPolynomial.Examples.IVP.Chebyshev.Example1421.Analytic
import RadiiPolynomial.Applications.IVP.Chebyshev.Analyticity

/-!
# Example 14.2.1 — the certified solution is analytic across the endpoints

The trajectory used at all three radii of `Analytic.lean` is analytic
on a neighbourhood of every point of `[-1, 1]`, including the endpoints.
Uniqueness is among all trajectories with the initial value; no analyticity
and no bound is asked of a competitor.
-/

open Metric Set RadiiPolynomial ChebyshevIVP Example1421
open scoped Topology

noncomputable section

namespace Example1421.Cert

/-- The existing radius-one certificate has an analytic canonical solution,
unique among all trajectories with the initial value. -/
theorem analytic_solution_existsUnique_radius_one :
    ∃ g : ℝ → Fin Example1421.L → ℝ,
      AnalyticOnNhd ℝ g (Set.Icc (-1 : ℝ) 1) ∧
      ChebyshevIVP.IsSolution (IVP.vectorField Example1421.f_cpoly) Example1421.p₀ 1 g ∧
      ∀ g' : ℝ → Fin Example1421.L → ℝ,
        g' (-1) = Example1421.p₀ → ContinuousOn g' (Set.Icc (-1 : ℝ) 1) →
        (∀ t ∈ Set.Ico (-1 : ℝ) 1,
          HasDerivWithinAt g' (IVP.vectorField Example1421.f_cpoly (g' t)) (Set.Ici t) t) →
          Set.EqOn g' g (Set.Icc (-1 : ℝ) 1) :=
  ⟨canonicalTrajectory,
    analyticOnNhd_x_sol (lt_of_lt_of_le one_lt_two Example1421.two_le_ν_val) _,
    canonical_solution R_traj_contractive_le_one⟩

end Example1421.Cert
