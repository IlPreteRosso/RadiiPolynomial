import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.LorenzEquation

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section
attribute [local irreducible] dim scale residualDen center gauges centerState

theorem coord_get (v : Array GI) (i : Nat) : coord v i = v[i]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rfl

theorem marked_center (o : Label) (i : Nat) (hi : i<dim) :
    markedCoeff i (centerState o) = ((center o)[i]!:ℂ)/(scale:ℂ) := by
  rw [markedCoeff, dite_eq_left hi, lpOneAlg.coeffCLM_apply, center_head_coeff]
  rw [coord_get]

/-- No reality assumption: this is the actual complex-linear extension. -/
theorem gauge_center_numerator (o : Label) (g : Gauge)
    (hl : g.left<dim) (hr : g.right<dim) :
    observeGauge g (centerState o) - (g.target:ℂ)/(scale:ℂ) =
      ((gaugeResidual (center o) g : GI):ℂ)/(residualDen:ℂ) := by
  have hs : (scale:ℂ) ≠ 0 := by norm_num [scale]
  simp only [observeGauge, add_apply, smul_apply,
    smul_eq_mul, marked_center o g.left hl, marked_center o g.right hr,
    gaugeResidual, map_mul, map_add, map_sub, map_ofNat, map_natCast, map_intCast]
  rw [residualDen]
  push_cast
  field_simp
  ring

theorem actual_gauge_indices (o : Label) (i : Fin 2) :
    (gauges o)[i.val]!.left < dim ∧ (gauges o)[i.val]!.right < dim := by
  cases o <;> fin_cases i <;> native_decide

theorem both_gauge_center_numerators (o : Label) (i : Fin 2) :
    observeGauge (gauges o)[i.val]! (centerState o) -
      ((gauges o)[i.val]!.target:ℂ)/(scale:ℂ) =
      ((gaugeResidual (center o) (gauges o)[i.val]! : GI):ℂ)/(residualDen:ℂ) :=
  gauge_center_numerator o _ (actual_gauge_indices o i).1 (actual_gauge_indices o i).2

theorem center_frequency (o : Label) :
    lpOneAlg.toRealSeq (centerState o) .frequency = (frequency (center o):ℂ)/(scale:ℂ) := by
  have h := center_head_coeff o (⟨1206, by decide +kernel⟩ : Fin dim)
  change lpOneAlg.toRealSeq (centerState o) .frequency = _ at h
  rw [h, coord_get]
  have hi : (center o)[1206]!.im=0 := (tables_checked o).2.2.2.1
  congr 1
  change (((center o)[1206]!:GI):ℂ) = ((coord (center o) 1206).re:ℂ)
  rw [coord_get, GaussianInt.toComplex_def, hi]
  simp

theorem center_rate (o : Label) :
    lpOneAlg.toRealSeq (centerState o) .rate = (exponent (center o):ℂ)/(scale:ℂ) := by
  have h := center_head_coeff o (⟨1207, by decide +kernel⟩ : Fin dim)
  change lpOneAlg.toRealSeq (centerState o) .rate = _ at h
  rw [h, coord_get]
  have hi : (center o)[1207]!.im=0 := (tables_checked o).2.2.2.2.1
  congr 1
  change (((center o)[1207]!:GI):ℂ) = ((coord (center o) 1207).re:ℂ)
  rw [coord_get, GaussianInt.toComplex_def, hi]
  simp

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
