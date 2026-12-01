import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.PhysicalWindows
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.BudgetSound
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ShootingInputs

/-! Enclose the actual chart traces throughout the shooting phase windows.
The right-hand window concerns the stable chart trace, not the last stored node. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

/-- The wide reference enclosures plus the proved chart allowances fit in the
six rational physical-coordinate intervals. Each reference box is evaluated once. -/
theorem physical_windows_checked : ∀ (side : Boundary) (i : Fin 3),
    let I := finiteTraceBox side true i
    let ε := chartValueAllowance side
    physicalWindowLower side i ≤ I.lo - ε ∧
      I.hi + ε ≤ physicalWindowUpper side i := by
  native_decide

/-- A true chart trace at any phase from the closed shooting ball lies in its
physical window. Only the value-error component of the trace control is used. -/
theorem physical_trace_window (side : Boundary) {P dP : ℝ → Spatial}
    (hP : TraceControl side P dP) {u : Coordinates}
    (hu : u ∈ Metric.closedBall normalCenter shootingRadius) :
    InPhysicalWindow side (P (physicalCoordinates u (phaseIndex side))) := by
  intro i
  let t := physicalCoordinates u (phaseIndex side)
  have ht := phase_coordinates_box hu side
  have href := finiteTraceBox_contains side (wide := true) ht i
  have h := hP.value_error t ht
  have hi := (norm_le_pi_norm (P t - finiteTrace side t) i).trans h
  have hguard := guardInterval_contains (ε := chartValueAllowance side) href
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs, chartValueAllowance] using hi)
  have hbound := physical_windows_checked side i
  exact ⟨(Rat.cast_le.mpr hbound.1).trans hguard.1,
    hguard.2.trans (Rat.cast_le.mpr hbound.2)⟩

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
