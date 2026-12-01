import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.NonconstantCycles

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
noncomputable section

def normalSolution (x : State) (t : ℝ) (j : Fin 3) := Real.exp (exponentReal x*t)*motion x 1 t j

private theorem variation_scaling (u v : Fin 3 → ℝ) (a : ℝ) (j : Fin 3) :
    variationalField u (fun i => a*v i) j = a*variationalField u v j := by
  fin_cases j <;> simp [variationalField] <;> ring

theorem normal_derivative (o : Label) (x : State) (hz : lorenzRows o x=0) (he : mirrorX x=x)
    (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => normalSolution x s j)
      (variationalField (motion x 0 t) (normalSolution x t) j) t := by
  have hl : HasDerivAt (fun s : ℝ => exponentReal x*s) (exponentReal x) t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (exponentReal x)
  have h := hl.exp.mul (motion_frame_deriv o x hz he t j)
  apply h.congr_deriv
  change _ = variationalField (motion x 0 t) (fun i => Real.exp (exponentReal x*t)*motion x 1 t i) j
  rw [variation_scaling]
  ring

theorem real_periodic_orbit_floquet_solution (o : Label) :
    ∃ x ∈ ball (centerState o) (correctionRadius o:ℝ), lorenzRows o x=0 ∧ mirrorX x=x ∧
      0<omega x ∧ (match o with | .ab => 0<exponentReal x | .aab => exponentReal x<0) ∧
      0<2*Real.pi/omega x ∧
      (∀ n, Function.Periodic (motion x n) (2*Real.pi/omega x)) ∧
      (∀ n, ¬∃ a : ℝ, ∀ t, motion x n t (distinguished n)=a) ∧
      (∀ t j, HasDerivAt (fun s => motion x 0 s j) (vectorField (motion x 0 t) j) t) ∧
      ∀ t j, HasDerivAt (fun s => normalSolution x s j)
        (variationalField (motion x 0 t) (normalSolution x t) j) t := by
  obtain ⟨x,hx,hz,he,hw,hp,hl,period,hf,_⟩:=physical_cycle_and_frame o
  refine ⟨x,hx,hz,he,hw,?_,hp,period,(fun n => motion_nonconstant o x n (ball_subset_closedBall hx) he),hf,
    normal_derivative o x hz he⟩
  cases o <;> exact hl

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
