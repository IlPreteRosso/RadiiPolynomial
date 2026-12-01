import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealizedProduct

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealCycles

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped BigOperators
noncomputable section

def linearObservation (n : Fin 2) (c : Fin 3) (t : ℝ) : State →L[ℂ] ℂ :=
  ∑ j : Fin 3, ((linearEntry c j:ℂ)/6) • value n j t

private theorem physical_linear (n : Fin 2) (c : Fin 3) (t : ℝ) (x : State) :
    rowValue n c t (modeLinear x)=linearObservation n c t x := by
  have h : (rowValue n c t).comp modeLinear = linearObservation n c t := by
    apply lpOneAlg.continuousLinearMap_ext
    intro p
    rw [ContinuousLinearMap.comp_apply,modeLinear_single]
    simp only [linearObservation,sum_apply,smul_apply,smul_eq_mul,value_atom]
    cases p with
    | frequency | rate => simp [linearMode,waveAtom]
    | mode a s k =>
      by_cases he : n=a <;> simp [linearMode,map_sum,row_atom,waveAtom,he,mul_ite,eq_comm]
  exact DFunLike.congr_fun h x

private theorem realized_zero (o : Label) (x : State) (hz : lorenzRows o x=0)
    (n : Fin 2) (j : Fin 3) (t : ℝ) :
    linearObservation n j t x + quadraticValue n j t x x=0 := by
  have he := congrArg (rowValue n j t) hz
  simpa only [lorenzRows,quadMap,add_apply,map_add,map_zero,gaugeConst,gaugeLinear,
    ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,row_atom,waveAtom,mul_zero,
    zero_add,add_zero,physical_linear,quadratic_synthesis] using he

def vectorField {K : Type*} [Field K] (u : Fin 3 → K) (j : Fin 3) : K :=
  match j.val with
  | 0 => 10*(u 1-u 0)
  | 1 => 28*u 0-u 1-u 0*u 2
  | _ => u 0*u 1-(8/3)*u 2

def variationalField {K : Type*} [Field K] (u v : Fin 3 → K) (j : Fin 3) : K :=
  match j.val with
  | 0 => 10*(v 1-v 0)
  | 1 => 28*v 0-v 1-(v 0*u 2+u 0*v 2)
  | _ => v 0*u 1+u 0*v 1-(8/3)*v 2

theorem zero_cycle_deriv (o : Label) (x : State) (hz : lorenzRows o x=0) (t : ℝ) (j : Fin 3) :
    stateCoeff .frequency x*slope 0 j t x = vectorField (fun s => value 0 s t x) j := by
  have he := realized_zero o x hz 0 j t
  fin_cases j <;> simp [linearObservation,smul_apply,smul_eq_mul,qvalue_apply,
    conv_apply,Fin.sum_univ_two,Fin.sum_univ_three,linearEntry,vectorField,stateCoeff,lpOneAlg.coeffCLM_apply] at he ⊢
    <;> linear_combination he

theorem zero_floquet_deriv (o : Label) (x : State) (hz : lorenzRows o x=0) (t : ℝ) (j : Fin 3) :
    stateCoeff .frequency x*slope 1 j t x = variationalField (fun s => value 0 s t x)
      (fun s => value 1 s t x) j - stateCoeff .rate x * value 1 j t x := by
  have he := realized_zero o x hz 1 j t
  fin_cases j <;> simp [linearObservation,smul_apply,smul_eq_mul,qvalue_apply,
    conv_apply,Fin.sum_univ_two,Fin.sum_univ_three,linearEntry,variationalField,stateCoeff,lpOneAlg.coeffCLM_apply] at he ⊢
    <;> linear_combination he

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
