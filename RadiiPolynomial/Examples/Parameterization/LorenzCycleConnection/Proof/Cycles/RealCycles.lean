import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealEquation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RawDerivativeBridge

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ResidualIdentity

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial Metric RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped ComplexConjugate
noncomputable section

private theorem coeff_error (x y : State) (p : Slot) (h : w p=1) :
    ‖lpOneAlg.toRealSeq x p - lpOneAlg.toRealSeq y p‖ ≤ ‖x-y‖ := by
  have e := lpOneAlg.norm_apply_le_norm (x-y) p
  rwa [lpOneAlg.norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,h,mul_one,
    lpOneAlg.toRealSeq_sub,Pi.sub_apply] at e

private theorem numerical_signs (o : Label) :
    2*(scale:ℤ)<frequency (center o) ∧
      (match o with
        | .ab => (scale:ℤ)<2*exponent (center o)
        | .aab => exponent (center o) < -(scale:ℤ)) := by cases o <;> native_decide

attribute [local irreducible] center centerState frequency exponent
set_option maxRecDepth 8192 in
theorem cycle_signs (o : Label) (x : State)
    (hx : x ∈ closedBall (centerState o) (correctionRadius o:ℝ)) :
    0 < (stateCoeff .frequency x).re ∧
      (match o with | .ab => 0 < (stateCoeff .rate x).re | .aab => (stateCoeff .rate x).re < 0) := by
  have hb : ‖x-centerState o‖ ≤ (correctionRadius o:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm] using hx
  have bound (p : Slot) (hp : w p=1) :
      |(stateCoeff p x).re-(stateCoeff p (centerState o)).re| ≤ (correctionRadius o:ℝ) :=
    (Complex.abs_re_le_norm (stateCoeff p x - stateCoeff p (centerState o))).trans ((coeff_error _ _ p hp).trans hb)
  have hw := bound .frequency rfl
  have hr := bound .rate rfl
  rw [center_frequency,Complex.div_natCast_re,Complex.intCast_re] at hw
  rw [center_rate,Complex.div_natCast_re,Complex.intCast_re] at hr
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hf : (2:ℝ)*(scale:ℝ)<frequency (center o) := by exact_mod_cast (numerical_signs o).1
  have hf' : (2:ℝ) < (frequency (center o):ℝ)/scale := (lt_div_iff₀ hs).mpr hf
  have hrad : (correctionRadius o:ℝ)<1/2 := by cases o <;> norm_num [correctionRadius]
  constructor
  · linarith [(abs_le.mp hw).1]
  · cases o with
    | ab =>
      have hn : (scale:ℝ) < 2*(exponent (center .ab):ℝ) := by exact_mod_cast (numerical_signs .ab).2
      have he : (1/2:ℝ)<(exponent (center .ab):ℝ)/scale := (lt_div_iff₀ hs).mpr (by linarith)
      change 0 < (stateCoeff .rate x).re
      linarith [(abs_le.mp hr).1]
    | aab =>
      have hn : (exponent (center .aab):ℝ)< -(scale:ℝ) := by exact_mod_cast (numerical_signs .aab).2
      have he : (exponent (center .aab):ℝ)/scale < -1 := (div_lt_iff₀ hs).mpr (by linarith)
      change (stateCoeff .rate x).re<0
      linarith [(abs_le.mp hr).2]

theorem real_cycle_floquet_pair (o : Label) :
    ∃ x ∈ ball (centerState o) (correctionRadius o:ℝ), lorenzRows o x=0 ∧ mirrorX x=x ∧
      0 < (stateCoeff .frequency x).re ∧
      (match o with | .ab => 0 < (stateCoeff .rate x).re | .aab => (stateCoeff .rate x).re < 0) ∧
      ∀ y ∈ closedBall (centerState o) (correctionRadius o:ℝ), lorenzRows o y=0 → y=x := by
  obtain ⟨x,hx,hz,hu⟩ := cycle_zero_of_column_identities o
    (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual.actual_returned_residual o) (actual_returned_derivative o)
  have he : mirrorX x=x := by
    apply hu
    · rw [mem_closedBall,dist_eq_norm,← mirror_center o,←map_sub]
      exact (mirror_le w w_reflect _).trans (by simpa only [mem_ball,dist_eq_norm] using le_of_lt (mem_ball.mp hx))
    · rw [←mirror_lorenzRows,hz,map_zero]
  have hs := cycle_signs o x (ball_subset_closedBall hx)
  refine ⟨x,hx,hz,he,hs.1,?_,hu⟩
  cases o <;> exact hs.2

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
