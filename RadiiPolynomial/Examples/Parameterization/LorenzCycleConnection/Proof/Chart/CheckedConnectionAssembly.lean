import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Problem
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.PhysicalAnchors

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ConditionalConnection

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.CycleSection

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DistinctCycles

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CyclesAndFrames

/-! The remaining input to the global connection is exactly the two
higher-order chart constructions based at the checked cycles. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Metric Filter
open scoped Topology

def selectedNormal : Label → ℝ | .ab => -1 | .aab => 1
def shootingSide : Label → Boundary | .ab => 0 | .aab => 1

structure CheckedBoundary (o : Label) (x : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State) where
  coefficients : Fin 3→FT chartNu
  lead : ∀ n : Fin 2, ∀ i k, toRealSeq (coefficients i) (n.val,k)=coeffRow x n i k
  equation : ChartEquation chartNu coefficients (omega x) (exponentReal x)
  reality : ∀ i, conjugateSymmetric chartNu (coefficients i)
  trace : TraceControl (shootingSide o)
    (chartTrace chartNu coefficients (omega x) (exponentReal x) (selectedNormal o))
    (chartTracePrime chartNu coefficients (omega x) (selectedNormal o))

private theorem actual_motion_periodic (x : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State)
    (hT : 0<2*Real.pi/omega x)
    (hP : Function.Periodic (motion x 0) (2*Real.pi/omega x))
    (hNC : ¬∃ c : ℝ, ∀ t, motion x 0 t (distinguished 0)=c)
    (hD : ∀ t i, HasDerivAt (fun s=>motion x 0 s i) (vectorField (motion x 0 t) i) t) :
    PeriodicSolution (motion x 0) (2*Real.pi/omega x) := by
  refine ⟨hT,hP,?_,?_⟩
  · by_contra h
    apply hNC
    refine ⟨motion x 0 0 (distinguished 0),fun t=>?_⟩
    have he : motion x 0 t=motion x 0 0 := by
      by_contra hne
      exact h ⟨t,0,hne⟩
    exact congrFun he _
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    apply (hD t i).congr_deriv
    fin_cases i <;> simp [vectorField,lorenz]; ring

theorem global_connection_of_checked_boundaries
    (build : ∀ o (x : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State),
      x∈ball (centerState o) (correctionRadius o:ℝ) →
      lorenzRows o x=0 → mirrorX x=x → Nonempty (CheckedBoundary o x)) :
    ∃ x y : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State,
      x∈ball (centerState .ab) (correctionRadius .ab:ℝ) ∧
      y∈ball (centerState .aab) (correctionRadius .aab:ℝ) ∧
      PeriodicSolution (motion x 0) (2*Real.pi/omega x) ∧
      PeriodicSolution (motion y 0) (2*Real.pi/omega y) ∧
      (¬∃ d : ℝ, ∀ t, motion x 0 t=motion y 0 (t+d)) ∧
      ∃ u ∈ ball normalCenter shootingRadius, ∃ γ : ℝ→Spatial,
        (∀ t, HasDerivAt γ (lorenz (γ t)) t) ∧
        InPhysicalWindow 0 (γ 0) ∧ InPhysicalWindow 1 (γ (160 * flightStep u)) ∧
        Tendsto (fun t => γ t-motion x 0 (t+physicalCoordinates u unstablePhase)) atBot (𝓝 0) ∧
        Tendsto (fun t => γ t-motion y 0
          ((t-(160:ℝ)*flightStep u)+physicalCoordinates u stablePhase)) atTop (𝓝 0) := by
  obtain ⟨x,hx,hz,hm,_,signA,hTx,hPx,hNCx,hDx,_⟩ := real_periodic_orbit_floquet_solution .ab
  obtain ⟨y,hy,hz',hm',_,signB,hTy,hPy,hNCy,hDy,_⟩ := real_periodic_orbit_floquet_solution .aab
  obtain ⟨A⟩ := build .ab x hx hz hm
  obtain ⟨B⟩ := build .aab y hy hz' hm'
  obtain ⟨u,h⟩ :=
    physical_connection_from_charts chartNu A.coefficients B.coefficients
      (omega x) (omega y) (exponentReal x) (exponentReal y)
      A.equation B.equation A.reality B.reality signA signB A.trace B.trace
  refine ⟨x,y,hx,hy,actual_motion_periodic x hTx (hPx 0) (hNCx 0) hDx,
    actual_motion_periodic y hTy (hPy 0) (hNCy 0) hDy,cycles_not_translates x y (ball_subset_closedBall hx) (ball_subset_closedBall hy) hm',
    u,And.imp_right ?_ h⟩
  rintro ⟨C,hC,hentry,hexit,hA,hB⟩
  refine ⟨C,hC,?_,?_,?_,?_⟩
  · rw [hentry]
    exact physical_trace_window 0 A.trace (u:=u) (ball_subset_closedBall (by simp only [h]))
  · rw [hexit]
    exact physical_trace_window 1 B.trace (u:=u) (ball_subset_closedBall (by simp only [h]))
  · simpa only [zero_section_motion A.coefficients x (A.lead 0)] using hA
  · simpa only [zero_section_motion B.coefficients y (B.lead 0)] using hB

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
