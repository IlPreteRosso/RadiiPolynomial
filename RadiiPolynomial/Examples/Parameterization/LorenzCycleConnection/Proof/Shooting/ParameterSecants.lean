import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ShootingInputs

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ScalarSecant

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.BudgetSound

/-! Exact mean-value secants for the two chart phases and the common
physical flight time. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem between_in_qInterval {T : QInterval} {a b s : ℝ}
    (ha : T.Contains a) (hb : T.Contains b) (hs : s∈Icc (min a b) (max a b)) :
    T.Contains s :=
  ⟨(le_min ha.1 hb.1).trans hs.1,hs.2.trans (max_le ha.2 hb.2)⟩

theorem derivative_inside_chart_column (side : Boundary) {P E : ℝ→Spatial}
    (h : TraceControl side P E) {t : ℝ} (ht : (phaseBox side true).Contains t) (i : Fin 3) :
    (chartColumnBox side i).Contains (E t i) := by
  have hv := finiteTracePrimeBox_contains side ht i
  have herr := (norm_le_pi_norm (E t-finiteTracePrime side t) i).trans (h.deriv_error t ht)
  apply rounded_contains
  exact guardInterval_contains hv
    (by simpa only [Pi.sub_apply,Real.norm_eq_abs,chartDerivativeAllowance] using herr)

theorem chart_secant (side : Boundary) {P E : ℝ→Spatial}
    (h : TraceControl side P E) {a b : ℝ}
    (ha : (phaseBox side true).Contains a) (hb : (phaseBox side true).Contains b) :
    ∃ v : Spatial, P a-P b=(a-b) • v ∧ ∀ i, (chartColumnBox side i).Contains (v i) := by
  let T := phaseBox side true
  have hder (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (T.lo:ℝ) (T.hi:ℝ)) :
      HasDerivWithinAt (fun s => P s i) (E t i) (Icc (T.lo:ℝ) (T.hi:ℝ)) t :=
    (hasDerivAt_pi.mp (h.deriv t ht) i).hasDerivWithinAt
  have hM (i : Fin 3) := scalar_secant (fun t => P t i) (fun t => E t i) (hder i) ha hb
  choose tv hm he using hM
  refine ⟨fun i => E (tv i) i,?_ ,fun i => derivative_inside_chart_column side h
    (between_in_qInterval ha hb (hm i)) i⟩
  funext i
  change P a i - P b i=(a-b)*E (tv i) i
  rw [he i,mul_comm]

private theorem time_endpoint_enclosed (j : Fin 160) {y : Coordinates}
    (hy : y∈closedBall normalCenter shootingRadius) {t : ℝ}
    (h₀ : 0≤t) (h₁ : t≤(timeCapQ:ℝ)) (ht : (timeBox true).Contains t) (i : Fin 3) :
    (stateEndpointBox j true i).Contains (forward j (node y j) t i) := by
  have hcert : certifiedState (j:=j) (wide:=true) (node y j) t :=
    ⟨ht,(node_certifiedState hy j).2⟩
  have H := state_endpoint_error_and_value j (local_node_mem hy j) h₀ h₁ hcert i
  apply rounded_contains
  exact guardInterval_contains H.1 (by
    simpa [stateRoundoff] using H.2)

def rawDurationBox (j : Fin 160) (i : Fin 3) : QInterval :=
  QInterval.mul (QInterval.point (1/160)) (lorenzInterval (stateEndpointBox j true) i)

theorem time_secant (j : Fin 160) {x y : Coordinates}
    (hx : x∈closedBall normalCenter shootingRadius) (hy : y∈closedBall normalCenter shootingRadius) :
    ∃ w : Spatial, forward j (node y j) (flightStep x) - image y j =
      (physicalCoordinates x duration-physicalCoordinates y duration) • w ∧
      ∀ i, (rawDurationBox j i).Contains (w i) := by
  let u := forward j (node y j)
  let a := flightStep x
  let b := flightStep y
  have hX := valid_step hx
  have hY := valid_step hy
  have h (i : Fin 3) (t : ℝ) (ht : t∈Icc (0:ℝ) (timeCapQ:ℝ)) :
      HasDerivWithinAt (fun s => u s i) (lorenz (u t) i) (Icc (0:ℝ) (timeCapQ:ℝ)) t :=
    hasDerivWithinAt_pi.mp ((forward_spec j (local_node_mem hy j)).2 t ht).1 i
  have hM (i : Fin 3) :=
    scalar_secant (fun t => u t i) (fun t => lorenz (u t) i) (h i)
      (show a∈Icc (0:ℝ) (timeCapQ:ℝ) from ⟨hX.1.le,hX.2⟩)
      (show b∈Icc (0:ℝ) (timeCapQ:ℝ) from ⟨hY.1.le,hY.2⟩)
  choose tv hm he using hM
  let w := fun i => lorenz (u (tv i)) i/160
  refine ⟨w,?_ ,?_⟩
  · funext i
    change u a i-u b i = (physicalCoordinates x duration-physicalCoordinates y duration)*w i
    rw [he]
    simp only [a,b,flightStep,w]
    ring
  · intro i
    have hi := hm i
    have ht : (timeBox true).Contains (tv i) :=
      between_in_qInterval (ball_time_box hx) (ball_time_box hy) hi
    have h₀ : (0:ℝ)≤tv i := (le_min hX.1.le hY.1.le).trans hi.1
    have h₁ : tv i≤(timeCapQ:ℝ) := hi.2.trans (max_le hX.2 hY.2)
    have hP := lorenzInterval_contains (fun l => time_endpoint_enclosed j hy h₀ h₁ ht l) i
    have hR := QInterval.mul_contains (QInterval.point_contains (1/160)) hP
    have he : ((1/160:ℚ):ℝ)*lorenz (forward j (node y j) (tv i)) i = w i := by
      simp only [w,u,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      ring
    rw [he] at hR
    exact hR

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
