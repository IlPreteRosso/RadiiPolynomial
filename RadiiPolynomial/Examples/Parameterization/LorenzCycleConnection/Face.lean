import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Certificate
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Problem

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection

open Metric Filter Shooting Data.Cycle
open scoped Topology

attribute [local irreducible] Metric.ball

private theorem physical_error_of_mem_ball {u : Coordinates}
    (hu : u ∈ ball normalCenter shootingRadius) (i : Index) (hi : 480 ≤ i.val) :
    |physicalCoordinates u i - (physicalCenterQ i : ℝ)| < 1/10^7 := by
  have h : ‖(u - normalCenter) i‖ < shootingRadius :=
    lt_of_le_of_lt (norm_le_pi_norm (u - normalCenter) i)
      (by simp only [← mem_ball_iff_norm, hu])
  change |u i - normalCenter i| < shootingRadius at h
  rw [← physical_center i, physicalCoordinates, physicalCoordinates, ← mul_sub, abs_mul,
    abs_of_pos (rowWeight_pos i)]
  have hw : (rowWeight i : ℝ) = 1/100 := by simp [rowWeight, Nat.not_lt.mpr hi]
  rw [hw]
  unfold shootingRadius at h
  linarith

/-- The regenerated connection between the distinct AB and AAB Lorenz cycles. -/
theorem ab_to_aab_connection : ConnectionGoal := by
  obtain ⟨x, y, hx, hy, px, py, hd, u, hu, γ, hγ, hentry, hexit, hback, hforward⟩ :=
    Chart.global_connection_of_checked_boundaries (fun o z hz hr hm =>
      Chart.Budget.build_actual_boundary o z (ball_subset_closedBall hz) hr hm)
  have hL : 160 * flightStep u = physicalCoordinates u duration := by unfold flightStep; ring
  rw [hL] at hexit hforward
  refine ⟨x, y, hx, hy, px, py, hd, physicalCoordinates u unstablePhase,
    physicalCoordinates u stablePhase, physicalCoordinates u duration, ?_, ?_, ?_, γ, hγ, hentry, hexit, hback, hforward⟩
  · exact physical_error_of_mem_ball hu unstablePhase (by decide)
  · exact physical_error_of_mem_ball hu stablePhase (by decide)
  · exact physical_error_of_mem_ball hu duration (by decide)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
