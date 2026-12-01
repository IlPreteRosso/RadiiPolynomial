import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.PolynomialEnclosures

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ShootingResidual

/-! The real endpoint lies in a checked Taylor box enlarged by the
residual error. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

theorem scaled_forward_spec (j : Fin 160) {x : Spatial} {h : ℝ}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (h₀ : 0≤h) (h₁ : h ≤ (timeCapQ:ℝ)) :
    (fun t : ℝ => forward j x (h*t)) 0 = x ∧
      ∀ t ∈ unitTime,
        HasDerivWithinAt (fun s : ℝ => forward j x (h*s))
          (h • lorenz (forward j x (h*t))) unitTime t ∧
        forward j x (h*t) ∈ closedBall (nodeCenter j) (tubeRadius j:ℝ) := by
  have hx' := forward_spec j hx
  have hmaps : MapsTo (fun t : ℝ => h*t) unitTime (Icc (0:ℝ) (timeCapQ:ℝ)) :=
    fun t ht => ⟨mul_nonneg h₀ ht.1,(mul_le_of_le_one_right h₀ ht.2).trans h₁⟩
  refine ⟨by simpa only [mul_zero] using hx'.1,?_⟩
  intro t ht
  have hs := hx'.2 (h*t) (hmaps ht)
  have hmul : HasDerivWithinAt (fun t : ℝ => h*t) h unitTime t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul h).hasDerivWithinAt
  exact ⟨hs.1.scomp t hmul hmaps,hs.2⟩

theorem state_path_error (j : Fin 160) {x : Spatial} {h t : ℝ} {wide : Bool}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (h₀ : 0≤h) (h₁ : h ≤ (timeCapQ:ℝ))
    (hcert : certifiedState (j:=j) (wide:=wide) x h)
    (ht : t∈unitTime) :
    ‖forward j x (h*t)-polynomialPath (statePoly h x) t‖ ≤ 9/10^17 := by
  have hp := scaled_forward_spec j hx h₀ h₁
  have hh := segment_residual_error j (h:=h) (ε:=1/10^17) h₀ h₁ (by norm_num)
    (hp.1.trans (state_initial h x).symm) hp.2
    (fun s hs => ⟨polynomial_derivative (statePoly h x) s,fun i =>
      (state_poly_bound hcert hs i).trans (by norm_num)⟩)
    (fun _ hs => state_poly_defect hcert hs) ht
  simpa only [div_eq_mul_inv,one_mul] using hh

theorem state_endpoint_error_and_value (j : Fin 160) {x : Spatial} {h : ℝ} {wide : Bool}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (h₀ : 0≤h) (h₁ : h ≤ (timeCapQ:ℝ))
    (hcert : certifiedState (j:=j) (wide:=wide) x h) (i : Fin 3) :
    (storedEndpoint j (stateSlot wide) i).Contains (polynomialPath (statePoly h x) 1 i) ∧
      |forward j x h i - polynomialPath (statePoly h x) 1 i| ≤ 1/10^15 := by
  refine ⟨state_poly_endpoint hcert i,?_⟩
  have hErr := state_path_error j hx h₀ h₁ hcert (t:=1) (by norm_num [unitTime])
  rw [mul_one] at hErr
  have hi := (norm_le_pi_norm (forward j x h-polynomialPath (statePoly h x) 1) i).trans hErr
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using hi.trans (by norm_num : (9:ℝ)/10^17≤1/10^15)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
