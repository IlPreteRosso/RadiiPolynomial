import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEquationLayers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.PhysicalCycles

/-! The checked cycle and Floquet equations provide the first
two Taylor rows of the very same Fourier–Taylor chart. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Parameterization.HomologicalInverse
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped ComplexConjugate
open RadiiPolynomial.Fourier

private theorem scalar_re {x : State} (he : mirrorX x=x) (p : Slot) (hp : reflSlot p=p) :
    ((stateCoeff p x).re:ℂ)=stateCoeff p x := by
  have h := mirror_at w w_reflect x p
  rw [he,hp] at h
  exact Complex.conj_eq_iff_re.mp h.symm

private theorem same_realization_of_eq {p q : ℤ→ℂ}
    (hp : Summable (fun k=>‖p k‖)) (hq : Summable (fun k=>‖q k‖))
    (he : ∀ t, realization p t=realization q t) : p=q := by
  have hs := (hp.add hq).of_nonneg_of_le (fun k=>norm_nonneg ((p-q) k))
    (fun k=>norm_sub_le _ _)
  have h := eq_zero_of_realization_eq_zero hs (funext fun t => by
    rw [realization_sub hp hq,he,sub_self,Pi.zero_apply])
  exact sub_eq_zero.mp h

private def ev (t : ℝ) : Layer chartNu →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ ((t:ℝ):AddCircle (2*Real.pi))).comp (circleLift chartNu).toAlgHom

private theorem ev_coeff (t : ℝ) (a : Layer chartNu) :
    ev t a=realization (toRealSeq a) t := circleLift_apply_coe chartNu a t

private theorem ev_stage (x : State) (n : Fin 2) (t : ℝ) (i : Fin 3) :
    ev t (layerSlice x n i)=value n i t x := by
  rw [ev_coeff,value_series]
  rfl

private theorem ev_cycle (x : State) (t : ℝ) (i : Fin 3) :
    ev t (cycleField chartNu (layerSlice x 0) i)=vectorField (fun j=>value 0 j t x) i := by
  fin_cases i <;> simp [cycleField,vectorField,ev_stage,map_ofNat,Algebra.smul_def,AlgHom.commutes]; ring

private theorem ev_lin (x : State) (t : ℝ) (i : Fin 3) :
    ev t (linearization chartNu (layerSlice x 0) (layerSlice x 1) i)=
      variationalField (fun j=>value 0 j t x) (fun j=>value 1 j t x) i := by
  rw [linearization_apply,map_sum,Fin.sum_univ_three]
  fin_cases i <;>
    simp [linearizationMatrix,variationalField,ev_stage,map_ofNat,Algebra.smul_def,AlgHom.commutes] <;> ring

private theorem layerAbs (a : Layer chartNu) :
    Summable (fun k : ℤ => ‖toRealSeq a k‖) := by
  apply (summable_norm a).of_nonneg_of_le (fun k=>norm_nonneg _)
  intro k
  rw [norm_eq_abs_toReal_mul_weight,geomFiberZ_weight]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ chartNu_ge.out)

theorem actual_base_chart_rows (o : Label) (x : State) (hz : lorenzRows o x=0)
    (hr : mirrorX x=x) :
    (∀ i k, denominator (omega x) (exponentReal x) 0 k * coeff (layerSlice x 0) i k =
        coeff (cycleField chartNu (layerSlice x 0)) i k) ∧
    HomologicalEq (omega x) (exponentReal x) 1 (linearization chartNu (layerSlice x 0))
      (layerSlice x 1) 0 := by
  have hOmega := scalar_re hr .frequency rfl
  have hRate := scalar_re hr .rate rfl
  have hBase (n : Fin 2) (i : Fin 3) :
      Summable (fun k => ‖coeffRow x n i k‖) := layerAbs (layerSlice x n i)
  have hScaled (n : Fin 2) (i : Fin 3) :
      Summable (fun k => ‖(stateCoeff Slot.frequency x)*derivCoeff (coeffRow x n i) k‖) := by
    simpa [norm_mul] using (slope_summable n i x).mul_left ‖stateCoeff Slot.frequency x‖
  constructor
  · intro i k
    let p k := stateCoeff Slot.frequency x*derivCoeff (coeffRow x 0 i) k
    let q := toRealSeq (cycleField chartNu (layerSlice x 0) i)
    have he (t : ℝ) : realization p t=realization q t := by
      change realization (stateCoeff Slot.frequency x • derivCoeff (coeffRow x 0 i)) t=_
      rw [realization_smul,←slope_series,←ev_coeff,ev_cycle]
      exact zero_cycle_deriv o x hz t i
    have h := congrFun (same_realization_of_eq (hScaled 0 i) (layerAbs (cycleField chartNu (layerSlice x 0) i)) he) k
    change _ = coeff (cycleField chartNu (layerSlice x 0)) i k at h
    rw [←h,coeff_layerSlice]
    rw [←hOmega]
    simp only [denominator,Nat.cast_zero,zero_mul,add_zero,derivCoeff,omega,coeffRow]
    ring
  · intro i k
    let p k := stateCoeff Slot.frequency x*derivCoeff (coeffRow x 1 i) k+
      stateCoeff Slot.rate x*coeffRow x 1 i k
    let q := toRealSeq (linearization chartNu (layerSlice x 0) (layerSlice x 1) i)
    have hA : Summable (fun k => ‖stateCoeff Slot.rate x * coeffRow x 1 i k‖) := by
      simpa [norm_mul] using (hBase 1 i).mul_left ‖stateCoeff Slot.rate x‖
    have hp : Summable (fun k=>‖p k‖) := ((hScaled 1 i).add hA).of_nonneg_of_le (fun k=> norm_nonneg (p k)) (fun k=>norm_add_le _ _)
    have he (t : ℝ) : realization p t=realization q t := by
      change realization ((fun k => stateCoeff Slot.frequency x * derivCoeff (coeffRow x 1 i) k)+
        fun k => stateCoeff Slot.rate x * coeffRow x 1 i k) t=_
      rw [realization_add (hScaled 1 i) hA]
      change realization (stateCoeff Slot.frequency x • derivCoeff (coeffRow x 1 i)) t+
        realization (stateCoeff Slot.rate x • coeffRow x 1 i) t=_
      rw [realization_smul,realization_smul,←slope_series,
        ←value_series,←ev_coeff,ev_lin]
      linear_combination zero_floquet_deriv o x hz t i
    have hh := congrFun (same_realization_of_eq hp (layerAbs (linearization chartNu (layerSlice x 0) (layerSlice x 1) i)) he) k
    have H : denominator (omega x) (exponentReal x) 1 k * coeff (layerSlice x 1) i k=p k := by
      rw [coeff_layerSlice]
      change _ * coeffRow x 1 i k=_
      simp only [p,denominator,derivCoeff,Nat.cast_one,one_mul]
      change (Complex.I*↑((stateCoeff Slot.frequency x).re)*↑k+↑((stateCoeff Slot.rate x).re)) * _=_
      rw [hOmega,hRate]
      ring
    rw [H,hh]
    simp [coeff,PiLp.zero_apply,toRealSeq_zero]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
