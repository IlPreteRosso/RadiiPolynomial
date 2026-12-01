import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.PhysicalRows

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
open scoped ComplexConjugate
noncomputable section

private theorem symmetric_row {x : State} (he : mirrorX x=x) (n : Fin 2) (j : Fin 3) (k : ℤ) :
    coeffRow x n j (-k)=conj (coeffRow x n j k) := by
  have h := mirror_at w w_reflect x (.mode n j (-k))
  rw [he] at h
  simpa only [coeffRow,reflSlot,neg_neg] using h

private theorem real_scalar {x : State} (he : mirrorX x=x) (p : Slot) (hp : reflSlot p=p) :
    ((stateCoeff p x).re:ℂ)=stateCoeff p x := by
  have eq := mirror_at w w_reflect x p
  rw [he,hp] at eq
  change stateCoeff p x = conj (stateCoeff p x) at eq
  have hz := congrArg Complex.im eq
  rw [Complex.conj_im] at hz
  apply Complex.ext
  · rfl
  · change 0=(stateCoeff p x).im
    linarith

theorem value_of_motion (x : State) (he : mirrorX x=x) (n : Fin 2) (j : Fin 3) (t : ℝ) :
    ((motion x n t j:ℝ):ℂ) = value n j (omega x*t) x := by
  rw [value_series];exact Fourier.ofReal_realRealization (symmetric_row he n j) _

private theorem motion_deriv (x : State) (n : Fin 2) (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => motion x n s j) ((slope n j (omega x*t) x).re * omega x) t := by
  have h := Fourier.hasDerivAt_realRealization (slope_summable n j x) (omega x*t)
  rw [slope_series]
  have htime : HasDerivAt (fun s : ℝ => omega x*s) (omega x) t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (omega x)
  exact h.comp t htime

theorem motion_period (x : State) (hw : 0<omega x) (n : Fin 2) :
    Function.Periodic (motion x n) (2*Real.pi/omega x) := by
  intro t
  funext j
  change Fourier.realRealization _ (omega x*(t+2*Real.pi/omega x))=_
  rw [show omega x*(t+2*Real.pi/omega x)=omega x*t+2*Real.pi by field_simp ]
  exact Fourier.realRealization_periodic _ _

theorem motion_cycle_deriv (o : Label) (x : State) (hz : lorenzRows o x=0) (he : mirrorX x=x)
    (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => motion x 0 s j) (vectorField (motion x 0 t) j) t := by
  apply (motion_deriv x 0 t j).congr_deriv
  have h := zero_cycle_deriv o x hz (omega x*t) j
  rw [←real_scalar he .frequency rfl] at h
  simp_rw [←value_of_motion x he] at h
  have r := congrArg Complex.re h
  fin_cases j <;> simp [vectorField,Complex.mul_re,omega] at r ⊢ <;> linarith

theorem motion_frame_deriv (o : Label) (x : State) (hz : lorenzRows o x=0) (he : mirrorX x=x)
    (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => motion x 1 s j)
      (variationalField (motion x 0 t) (motion x 1 t) j - exponentReal x*motion x 1 t j) t := by
  apply (motion_deriv x 1 t j).congr_deriv
  have h := zero_floquet_deriv o x hz (omega x*t) j
  rw [←real_scalar he .frequency rfl,←real_scalar he .rate rfl] at h
  simp_rw [←value_of_motion x he] at h
  have r := congrArg Complex.re h
  fin_cases j <;> simp [variationalField,Complex.mul_re,omega,exponentReal] at r ⊢ <;> linarith

theorem physical_cycle_and_frame (o : Label) :
    ∃ x ∈ ball (centerState o) (correctionRadius o:ℝ), lorenzRows o x=0 ∧ mirrorX x=x ∧
      0<omega x ∧ 0<2*Real.pi/omega x ∧
      (match o with | .ab => 0<exponentReal x | .aab => exponentReal x<0) ∧
      (∀ n, Function.Periodic (motion x n) (2*Real.pi/omega x)) ∧
      (∀ t j, HasDerivAt (fun s => motion x 0 s j) (vectorField (motion x 0 t) j) t) ∧
      ∀ t j, HasDerivAt (fun s => motion x 1 s j)
        (variationalField (motion x 0 t) (motion x 1 t) j - exponentReal x*motion x 1 t j) t := by
  obtain ⟨x,hx,hz,he,hw,hl,_⟩:=real_cycle_floquet_pair o
  have hp : 0<omega x := hw
  refine ⟨x,hx,hz,he,hp,div_pos (by positivity) hp,?_,motion_period x hp,
    motion_cycle_deriv o x hz he,motion_frame_deriv o x hz he⟩
  cases o <;> exact hl

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
