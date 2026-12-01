import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleReturnTransport

/-! The exact archived defect and forcing bounds give the nonlinear
chart's sampled homological returns. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
attribute [local irreducible] RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.center RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.inverseMatrix
  RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.headMasses RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.nearBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.allColumnMasses
  RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.midBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.derivBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.headBound

private theorem finish_sample
    (n : ℕ) (a b : Stage chartNu) (ω ω₀ ell ell₀ : ℝ)
    (P : WeakStage chartNu→L[ℂ]Stage chartNu)
    (q0 g d r G : ℝ)
    (h0 : ‖1-P.comp (weakHomological chartNu ω₀ ell₀ n (linearization chartNu b))‖≤q0)
    (hF : ‖P.comp (forcingWeak chartNu)‖≤g)
    (hD : ‖P.comp (eulerOf chartNu)‖≤d)
    (hW : |ω-ω₀|≤r) (hL : |ell-ell₀|≤r) (hA : ‖a-b‖≤r)
    (inj : Function.Injective P)
    (hQ : q0+r*(d+(n+2:ℕ)*g)<1)
    (hG : g/(1-(q0+r*(d+(n+2:ℕ)*g)))≤G) :
    GoodReturn chartNu ω ell (linearization chartNu a) n G := by
  have h := perturb_defect chartNu ω ω₀ ell ell₀ n a b P q0 g d r h0 hF hD hW hL hA
  obtain ⟨U,hU,hE⟩ := sampled_return_of_weak_preconditioner chartNu ω ell n
    (linearization chartNu a) P inj g _ hF h hQ
  exact ⟨U,hU.trans hG,hE⟩

theorem sampled_concrete_return (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ))
    (p : ℕ×ℚ) (hp : p∈sampleCaps o) :
    GoodReturn chartNu (omega x) (exponentReal x)
      (linearization chartNu (layerSlice x 0)) p.1 (p.2:ℝ) := by
  let n := p.1
  let v := center o
  let m := inverseMatrix o n
  let cs := allColumnMasses m
  let H := headBound (headMasses m v n)
  let f := farBound v n
  let z := nearBound v cs n
  let g := midBound cs v
  let d := derivBound cs v
  let q0 := H+max z f
  let q := q0+rho o*(d+(n+2:ℕ)*g)
  let a := layerSlice x 0
  let b := centerLayer o
  have hG : ‖(candidateReturn o n).comp (forcingWeak chartNu)‖≤(g:ℝ) :=
    candidate_mid_bound o n
  have hD : ‖(candidateReturn o n).comp (eulerOf chartNu)‖≤(d:ℝ) :=
    candidate_euler_bound o n
  have hRaw := nominal_return_defect o n (sample_digits_safe o p hp)
  have hCap : (q0:ℝ)=nominalCapR o n := by
    simp only [q0,nominalCapR,H,z,f,cs,m,v,Rat.cast_add,Rat.cast_max]
  have hL : (1-(candidateReturn o n).comp (weakHomological chartNu (nominalOmega v) (nominalEll v) n
      (linearization chartNu b)))=sampledStageDefect o n := by
    dsimp only [sampledStageDefect,v,b]
  have h0 : ‖1-(candidateReturn o n).comp (weakHomological chartNu (nominalOmega v) (nominalEll v) n
      (linearization chartNu b))‖≤(q0:ℝ) := by
    rw [hL,hCap]
    exact hRaw
  have hB : ‖a-b‖≤(rho o:ℝ) := by
    refine (slice_error_le x (centerState o) 0).trans ?_
    simpa only [mem_closedBall,dist_eq_norm,show correctionRadius o=rho o by cases o <;> rfl] using hx
  have hω : |omega x-nominalOmega v|≤(rho o:ℝ) := by
    simpa only [actualReferenceFrequency,nominalOmega,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,v]
      using frequency_ball_change o x hx
  have hRate : |exponentReal x-nominalEll v|≤(rho o:ℝ) := rate_ball_change o x hx
  have HG := all_sample_bounds o p hp
  have hqEq : (assembledBound o n m).1=q := by
    simp only [assembledBound,q,q0,H,f,z,g,d,m,v,cs,max_comm f z]
  have h1 : (q:ℝ)<1 := by
    rw [←hqEq,←Rat.cast_one]
    exact Rat.cast_lt.mpr HG.1
  have h2 : (g:ℝ)/(1-(q:ℝ))≤(p.2:ℝ) := by
    have he : (assembledBound o n m).2=g/(1-q) := by
      simp only [assembledBound,g,q,q0,H,f,z,d,m,v,cs,max_comm f z]
    have hh : ((assembledBound o n m).2:ℝ)≤(p.2:ℝ) := Rat.cast_le.mpr HG.2
    simpa only [he,Rat.cast_div,Rat.cast_sub,Rat.cast_one] using hh
  have hq : (q:ℝ)=(q0:ℝ)+(rho o:ℝ)*((d:ℝ)+(n+2:ℕ)*(g:ℝ)) := by
    simp only [q,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  have hi := decoded_candidate_injective o p hp
  have hQ : (q0:ℝ)+(rho o:ℝ)*((d:ℝ)+(n+2:ℕ)*(g:ℝ))<1 := by
    rw [←hq]
    exact h1
  have hZ : (g:ℝ)/(1-((q0:ℝ)+(rho o:ℝ)*((d:ℝ)+(n+2:ℕ)*(g:ℝ))))≤(p.2:ℝ) := by
    rw [←hq]
    exact h2
  change GoodReturn chartNu (omega x) (exponentReal x) (linearization chartNu a) n (p.2:ℝ)
  refine finish_sample n a b (omega x) (nominalOmega v) (exponentReal x) (nominalEll v)
    (candidateReturn o n) (q0:ℝ) (g:ℝ) (d:ℝ) (rho o:ℝ) (p.2:ℝ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h0
  · exact hG
  · exact hD
  · exact hω
  · exact hRate
  · exact hB
  · rw [show n=p.1 from rfl]
    exact hi
  · exact hQ
  · exact hZ

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
