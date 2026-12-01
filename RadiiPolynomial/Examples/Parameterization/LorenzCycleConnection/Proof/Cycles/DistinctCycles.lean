import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.OrbitPeriods

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
noncomputable section

private theorem separated_centers :
    4*(scale:ℤ)<frequency (center .ab) ∧ 4*frequency (center .aab)<11*(scale:ℤ) := by native_decide

attribute [local irreducible] center centerState frequency
set_option maxRecDepth 8192 in
private theorem freq_close (o : Label) (x : State)
    (hx : x ∈ closedBall (centerState o) (correctionRadius o:ℝ)) :
    |omega x-(frequency (center o):ℝ)/(scale:ℝ)| < 1/10 := by
  have hn := lpOneAlg.norm_apply_le_norm (x-centerState o) Slot.frequency
  rw [lpOneAlg.norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,
    lpOneAlg.toRealSeq_sub,Pi.sub_apply,show w .frequency=1 from rfl,mul_one] at hn
  have h := (Complex.abs_re_le_norm (stateCoeff .frequency x-stateCoeff .frequency (centerState o))).trans hn
  rw [Complex.sub_re,center_frequency,Complex.div_natCast_re,Complex.intCast_re] at h
  have hb : ‖x-centerState o‖ ≤ (correctionRadius o:ℝ) := by simpa only [mem_closedBall,dist_eq_norm] using hx
  exact (h.trans hb).trans_lt (by cases o <;> norm_num [correctionRadius])

theorem different_frequencies (x y : State)
    (hx : x ∈ closedBall (centerState .ab) (correctionRadius .ab:ℝ))
    (hy : y ∈ closedBall (centerState .aab) (correctionRadius .aab:ℝ)) :
    omega y < omega x := by
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have ha : (4:ℝ)*(scale:ℝ)<(frequency (center .ab):ℝ) := by exact_mod_cast separated_centers.1
  have hb : (4:ℝ)*(frequency (center .aab):ℝ)<11*(scale:ℝ) := by exact_mod_cast separated_centers.2
  have fa := (lt_div_iff₀ hs).mpr ha
  have fb : (frequency (center .aab):ℝ)/scale < 11/4 := (div_lt_iff₀ hs).mpr (by linarith)
  linarith [(abs_lt.mp (freq_close .ab x hx)).1,(abs_lt.mp (freq_close .aab y hy)).2]

theorem cycles_not_translates (x y : State)
    (hx : x ∈ closedBall (centerState .ab) (correctionRadius .ab:ℝ))
    (hy : y ∈ closedBall (centerState .aab) (correctionRadius .aab:ℝ)) (he : mirrorX y=y) :
    ¬ ∃ s : ℝ, ∀ t, motion x 0 t=motion y 0 (t+s) := by
  rintro ⟨s,h⟩
  have hw : 0<omega x := (cycle_signs .ab x hx).1
  have hw' : 0<omega y := (cycle_signs .aab y hy).1
  let a := 2*Real.pi/omega x
  have ha : 0<a := div_pos (by positivity) hw
  have per : Function.Periodic (motion y 0) a := by
    intro t
    calc
      _ = motion x 0 ((t-s)+a) := by rw [h]; congr 1;ring
      _ = motion x 0 (t-s) := motion_period x hw 0 (t-s)
      _ = _ := by rw [h,sub_add_cancel]
  have hle := positive_period_minimal .aab y hy he ha per
  have hlt : a<2*Real.pi/omega y := div_lt_div_of_pos_left (by positivity) hw' (different_frequencies _ _ hx hy)
  exact (not_lt_of_ge hle) hlt

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
