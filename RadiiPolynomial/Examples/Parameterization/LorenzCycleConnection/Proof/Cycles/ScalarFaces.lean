import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.GaugeCheck

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale residualDen center gauges centerState

theorem atom_scalar_zero (p i j : Slot) (hp : p=.frequency ∨ p=.rate) :
    lpOneAlg.toRealSeq (atom i j) p = 0 := by
  rcases hp with rfl | rfl <;> cases i <;> cases j <;>
    simp only [atom, select]
  all_goals try split_ifs
  all_goals simp [lpOneAlg.toRealSeq_single, lpOneAlg.toRealSeq_zero]

theorem quadratic_scalar_zero (p : Slot) (hp : p=.frequency ∨ p=.rate) (x y : State) :
    lpOneAlg.toRealSeq (quadratic x y) p = 0 := by
  let read : Rows →L[ℂ] ℂ := lpOneAlg.coeffCLM p
  have h : (ContinuousLinearMap.compL ℂ State Rows ℂ read).comp quadratic =
      (0 : State →L[ℂ] State →L[ℂ] ℂ) := by
    apply lpOneAlg.continuousLinearMap_ext
    intro i
    apply lpOneAlg.continuousLinearMap_ext
    intro j
    change lpOneAlg.toRealSeq (quadratic (lpOneAlg.single i 1) (lpOneAlg.single j 1)) p = 0
    rw [quadratic_single]
    exact atom_scalar_zero p i j hp
  have hxy := congrArg (fun T : State →L[ℂ] State →L[ℂ] ℂ => T x y) h
  exact hxy

theorem modeLinear_scalar_zero (p : Slot) (hp : p=.frequency ∨ p=.rate) (x : State) :
    lpOneAlg.toRealSeq (modeLinear x) p = 0 := by
  let read : Rows →L[ℂ] ℂ := lpOneAlg.coeffCLM p
  have h : read.comp modeLinear = (0 : State →L[ℂ] ℂ) := by
    apply lpOneAlg.continuousLinearMap_ext
    intro i
    change lpOneAlg.toRealSeq (modeLinear (lpOneAlg.single i 1)) p = 0
    rw [modeLinear_single]
    change lpOneAlg.coeffCLM (𝕜:=ℂ) (E:=WeightedScalar ℂ weak) p (linearMode i) = (0:ℂ)
    rcases hp with rfl | rfl <;> cases i <;>
      simp [linearMode,map_sum,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,lpOneAlg.toRealSeq_zero]
  exact congrArg (fun T : State →L[ℂ] ℂ => T x) h

theorem rows_frequency (o : Label) (x : State) :
    lpOneAlg.toRealSeq (lorenzRows o x) .frequency =
      observeGauge (gauges o)[0]! x - ((gauges o)[0]!.target:ℂ)/(scale:ℂ) := by
  simp only [lorenzRows,quadMap,add_apply,lpOneAlg.toRealSeq_add,Pi.add_apply,
    modeLinear_scalar_zero .frequency (Or.inl rfl),
    quadratic_scalar_zero .frequency (Or.inl rfl),gaugeConst,gaugeLinear,
    ContinuousLinearMap.smulRight_apply,lpOneAlg.toRealSeq_smul,Pi.smul_apply,smul_eq_mul,
    lpOneAlg.toRealSeq_single]
  simp
  ring

theorem rows_rate (o : Label) (x : State) :
    lpOneAlg.toRealSeq (lorenzRows o x) .rate =
      observeGauge (gauges o)[1]! x - ((gauges o)[1]!.target:ℂ)/(scale:ℂ) := by
  simp only [lorenzRows,quadMap,add_apply,lpOneAlg.toRealSeq_add,Pi.add_apply,
    modeLinear_scalar_zero .rate (Or.inr rfl),
    quadratic_scalar_zero .rate (Or.inr rfl),gaugeConst,gaugeLinear,
    ContinuousLinearMap.smulRight_apply,lpOneAlg.toRealSeq_smul,Pi.smul_apply,smul_eq_mul,
    lpOneAlg.toRealSeq_single]
  simp
  ring

theorem frequency_rows_center (o : Label) :
    lpOneAlg.toRealSeq (lorenzRows o (centerState o)) .frequency =
      (gaugeResidual (center o) (gauges o)[0]! : ℂ)/(residualDen:ℂ) := by
  rw [rows_frequency]
  exact both_gauge_center_numerators o 0

theorem rate_rows_center (o : Label) :
    lpOneAlg.toRealSeq (lorenzRows o (centerState o)) .rate =
      (gaugeResidual (center o) (gauges o)[1]! : ℂ)/(residualDen:ℂ) := by
  rw [rows_rate]
  exact both_gauge_center_numerators o 1

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
