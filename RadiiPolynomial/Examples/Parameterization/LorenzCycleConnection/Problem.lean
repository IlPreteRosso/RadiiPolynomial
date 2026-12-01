import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Numbers
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.PhysicalWindows

/-! The fixed regenerated AB-to-AAB connection problem. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

/-- A nonconstant periodic solution of the real Lorenz equation. -/
def PeriodicSolution (u : ℝ→Spatial) (T : ℝ) : Prop :=
  0<T ∧ Function.Periodic u T ∧ (∃ s t, u s≠u t) ∧
    ∀ t, HasDerivAt u (lorenz (u t)) t

open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Metric Filter
open scoped Topology

/-- The real all-time connection between the two specified periodic motions. -/
def ConnectionGoal : Prop :=
    ∃ x y : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State,
      x∈ball (centerState .ab) (correctionRadius .ab:ℝ) ∧
      y∈ball (centerState .aab) (correctionRadius .aab:ℝ) ∧
      PeriodicSolution (motion x 0) (2*Real.pi/omega x) ∧
      PeriodicSolution (motion y 0) (2*Real.pi/omega y) ∧
      (¬∃ d : ℝ, ∀ t, motion x 0 t=motion y 0 (t+d)) ∧
      ∃ α β L : ℝ,
        |α - (unstablePhaseCenter : ℝ)| < 1/10^7 ∧
        |β - (stablePhaseCenter : ℝ)| < 1/10^7 ∧
        |L - (flightCenter : ℝ)| < 1/10^7 ∧
        ∃ γ : ℝ → Spatial,
          (∀ t, HasDerivAt γ (lorenz (γ t)) t) ∧
          InPhysicalWindow 0 (γ 0) ∧ InPhysicalWindow 1 (γ L) ∧
          Tendsto (fun t => γ t - motion x 0 (t + α)) atBot (𝓝 0) ∧
          Tendsto (fun t => γ t - motion y 0 ((t - L) + β)) atTop (𝓝 0)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
