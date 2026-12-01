import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.VariationEnclosures

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowEndpoint

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.BudgetSound

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.SecantColumns

import Mathlib.Analysis.Calculus.Deriv.Add

/-! Bounded matrix secants of the actual Lorenz flow at equal times. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric Finset

private theorem midpoint_error {x y p q : Spatial} {E : ℝ}
    (hx : ‖x-p‖≤E) (hy : ‖y-q‖≤E) :
    ‖midpoint x y-midpoint p q‖ ≤ E := by
  have he : midpoint x y-midpoint p q = (1/2:ℝ) • ((x-p)+(y-q)) := by
    funext i
    simp only [midpoint,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hh := (norm_add_le (x-p) (y-q)).trans (add_le_add hx hy)
  linarith [mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤1/2)]

private theorem col_residual_at_actual_midpoint (j : Fin 160) {x y : Spatial} {h : ℝ}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (hy : y ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (h₀ : 0≤h) (h₁ : h≤(timeCapQ:ℝ))
    (hcx : certifiedState (j:=j) (wide:=true) x h)
    (hcy : certifiedState (j:=j) (wide:=true) y h)
    (k : Fin 3) {t : ℝ} (ht : t∈unitTime) :
    let z := columnPoly h (midCoefficients (statePoly h x) (statePoly h y)) k
    let L := lorenzLinear (midpoint (forward j x (h*t)) (forward j y (h*t)))
    ‖polynomialDerivative z t - h • L (polynomialPath z t)‖ ≤ 2/10^17 := by
  let c := midPoly (statePoly h x) (statePoly h y)
  let z := columnPoly h (midCoefficients (statePoly h x) (statePoly h y)) k
  let L := lorenzLinear (midpoint (forward j x (h*t)) (forward j y (h*t)))
  let M := lorenzLinear (polynomialPath c t)
  let w := polynomialPath z t
  let wd := polynomialDerivative z t
  have hcv := midCoefficients_contains j h x y hcx hcy
  have hcs := midCoefficients_supported h x y
  have hres : ‖wd-h • M w‖ ≤ 1/10^17 := columnPoly_defect hcx.1 hcv hcs ht k
  have hnorm : ‖w‖≤2 := columnPoly_bound hcx.1 hcv ht k
  have hxErr := state_path_error j hx h₀ h₁ hcx ht
  have hyErr := state_path_error j hy h₀ h₁ hcy ht
  have hmid : ‖midpoint (forward j x (h*t)) (forward j y (h*t))-polynomialPath c t‖ ≤ 9/10^17 := by
    rw [show polynomialPath c t = _ from midPoly_eval _ _ _]
    exact midpoint_error hxErr hyErr
  have hLM : ‖M-L‖ ≤ 18/10^17 := by
    rw [← norm_sub_rev]
    exact (norm_lorenzLinear_sub_le _ _).trans (by linarith)
  have hprod : ‖(M-L) w‖ ≤ (18/10^17 : ℝ)*2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hLM hnorm (norm_nonneg _) (by norm_num))
  have hh : h≤3/200 := by simpa [timeCapQ] using h₁
  change ‖wd-h • L w‖ ≤ _
  have he : wd-h • L w=(wd-h • M w)+h • (M-L) w := by
    simp only [sub_apply,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add hres ?_) |>.trans (by
    norm_num : (1:ℝ)/10^17+(3/200)*(18/10^17*2) ≤ 2/10^17)
  rw [norm_smul,Real.norm_of_nonneg h₀]
  exact mul_le_mul hh hprod (norm_nonneg _) (by norm_num)

/-- A matrix chosen for two initial states represents their exact
same-time difference and lies in the checked variational entry boxes. -/
theorem same_time_secant (j : Fin 160) {x y : Spatial} {h : ℝ}
    (hx : x ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (hy : y ∈ closedBall (nodeCenter j) (nodeRadiusQ:ℝ))
    (h₀ : 0≤h) (h₁ : h≤(timeCapQ:ℝ))
    (hcx : certifiedState (j:=j) (wide:=true) x h)
    (hcy : certifiedState (j:=j) (wide:=true) y h) :
    ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
      J.mulVec (x-y) = forward j x h-forward j y h ∧
        ∀ i k, (variationalEndpointBox j k i).Contains (J i k) := by
  let u := fun t => forward j x (h*t)
  let v := fun t => forward j y (h*t)
  let δ := x-y
  let c := midCoefficients (statePoly h x) (statePoly h y)
  let p := fun k => columnPoly h c k
  let z := fun t : ℝ => ∑ k : Fin 3, δ k • polynomialPath (p k) t
  let z' := fun t : ℝ => ∑ k : Fin 3, δ k • polynomialDerivative (p k) t
  have hu := scaled_forward_spec j hx h₀ h₁
  have hv := scaled_forward_spec j hy h₀ h₁
  have hinit : z 0=u 0-v 0 := by
    rw [show u 0=x from hu.1,show v 0=y from hv.1]
    change (∑ k : Fin 3, δ k • polynomialPath (p k) 0) = δ
    funext i
    simp only [p,columnPoly_initial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  have hder (t : ℝ) (ht : t∈unitTime) :
      HasDerivWithinAt z (z' t) unitTime t := by
    apply HasDerivWithinAt.fun_sum
    intro k hk
    exact (polynomial_derivative (p k) t).const_smul (δ k)
  have hres (t : ℝ) (ht : t∈unitTime) :
      ‖z' t-h • lorenzLinear (midpoint (u t) (v t)) (z t)‖ ≤ (6/10^17:ℝ)*‖δ‖ := by
    let L := lorenzLinear (midpoint (u t) (v t))
    have he : z' t-h • L (z t) =
        ∑ k : Fin 3, δ k • (polynomialDerivative (p k) t-h • L (polynomialPath (p k) t)) := by
      simp only [z',z,map_sum,map_smul,Finset.smul_sum,smul_sub,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [smul_comm h]
    rw [he]
    calc
      _ ≤ ∑ k : Fin 3, ‖δ k •
          (polynomialDerivative (p k) t-h • L (polynomialPath (p k) t))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin 3, ‖δ‖*(2/10^17:ℝ) := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_smul,Real.norm_eq_abs]
        have hc := col_residual_at_actual_midpoint j hx hy h₀ h₁ hcx hcy k ht
        have hδ : |δ k|≤‖δ‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm δ k
        exact mul_le_mul hδ hc (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Finset.sum_const]; ring
  have hE := secant_residual_error (h:=h) (ε:=(6/10^17:ℝ)*‖δ‖) h₀ h₁
    (by positivity) hinit
    (fun t ht => ⟨(hu.2 t ht).1,nodeTube_le j (hu.2 t ht).2⟩)
    (fun t ht => ⟨(hv.2 t ht).1,nodeTube_le j (hv.2 t ht).2⟩)
    hder hres (t:=1) (by norm_num [unitTime])
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i k => polynomialPath (p k) 1 i
  have hAz : A.mulVec δ=z 1 := by
    funext i
    simp only [A,z,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hErr : ‖forward j x h-forward j y h-A.mulVec δ‖ ≤ (1/10^15:ℝ)*‖δ‖ := by
    rw [hAz]
    have hh : u 1=forward j x h := by simp [u]
    have hv' : v 1=forward j y h := by simp [v]
    rw [hh,hv'] at hE
    have hle : 9*((6/10^17:ℝ)*‖δ‖) ≤ (1/10^15:ℝ)*‖δ‖ := by linarith [norm_nonneg δ]
    exact hE.trans hle
  obtain ⟨B,hB,hBound⟩ := correction_of_secant_error δ
    (forward j x h-forward j y h-A.mulVec δ) (1/10^15) (by norm_num) hErr
  refine ⟨A+B,by rw [Matrix.add_mulVec,hB]; abel,?_⟩
  intro i k
  apply rounded_contains
  apply guardInterval_contains (x:=A i k)
  · exact columnPoly_endpoint hcx.1 (midCoefficients_contains j h x y hcx hcy) k i
  · simp only [Matrix.add_apply,add_sub_cancel_left]
    rw [show (secantRoundoff:ℝ)=1/10^15 by norm_num [secantRoundoff]]
    exact hBound i k

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
