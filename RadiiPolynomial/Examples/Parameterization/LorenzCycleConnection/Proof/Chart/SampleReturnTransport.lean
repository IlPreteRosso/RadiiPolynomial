import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NominalDefect

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ActualChartParameters

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ReturnCoverage

/-! The archive supplies a checked homological return at each of the
sampled orders on the whole actual cycle enclosure. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
attribute [local irreducible] RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.center RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.inverseMatrix
  RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.headMasses RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.nearBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.allColumnMasses
  RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.midBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.derivBound RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head.headBound

private theorem lifted_defect_bound
    (D : FlatStage chartNu→L[ℂ]FlatStage chartNu) (L : Stage chartNu→L[ℂ]Stage chartNu)
    (q : ℝ) (h : ‖D‖≤q)
    (e : ∀ x, L x=(flatEquiv chartNu).symm (D (flatEquiv chartNu x))) :
    ‖L‖≤q := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg D).trans h)
  intro x
  rw [e,LinearIsometryEquiv.norm_map]
  exact ((ContinuousLinearMap.le_opNorm D _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

def sampledStageDefect (o : Label) (n : ℕ) : Stage chartNu→L[ℂ]Stage chartNu :=
  1-(candidateReturn o n).comp (weakHomological chartNu (nominalOmega (center o))
    (nominalEll (center o)) n (linearization chartNu (centerLayer o)))

def nominalCapR (o : Label) (n : ℕ) : ℝ :=
  (headBound (headMasses (inverseMatrix o n) (center o) n):ℝ)+
    max (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ)
      (farBound (center o) n:ℝ)

theorem nominal_return_defect (o : Label) (n : ℕ)
    (hs : ∀ i : Key, ∀ j : Fin 3, safe (GProduct (inverseMatrix o n) (center o) i.val j.val)) :
    ‖sampledStageDefect o n‖≤nominalCapR o n := by
  let F : Stage chartNu→L[ℂ]WeakStage chartNu :=
    weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) n
      (linearization chartNu (centerLayer o))
  let E : FlatStage chartNu→L[ℂ]Stage chartNu :=
    (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R : WeakStage chartNu→L[ℂ]FlatStage chartNu := flatReturn o n
  have he : candidateReturn o n=E.comp R := by
    unfold candidateReturn R flatReturn E
    rfl
  have hD : nominalDefect o n=1-R.comp (F.comp E) := by
    simp only [nominalDefect,R,F,E]
  let L : Stage chartNu→L[ℂ]Stage chartNu := sampledStageDefect o n
  have e (x : Stage chartNu) :
      L x=(flatEquiv chartNu).symm ((nominalDefect o n) (flatEquiv chartNu x)) := by
    dsimp only [L,sampledStageDefect]
    rw [he,hD]
    simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self,
      E,F,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply,map_sub]
  have hh : ‖nominalDefect o n‖≤nominalCapR o n := nominal_defect_bound o n hs
  exact lifted_defect_bound (nominalDefect o n) L (nominalCapR o n) hh e

theorem real_field_bound (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    ‖linearization chartNu (layerSlice x 0)‖≤(fieldBound o:ℝ) := by
  let u := linearization chartNu (layerSlice x 0)
  let v := linearization chartNu (centerLayer o)
  have he : u=(u-v)+v := (sub_add_cancel u v).symm
  have hB : ‖layerSlice x 0-centerLayer o‖≤(rho o:ℝ) := by
    refine (slice_error_le x (centerState o) 0).trans ?_
    simpa only [mem_closedBall,dist_eq_norm,show correctionRadius o=rho o by cases o <;> rfl] using hx
  have h := (linearization_sub_bound chartNu (layerSlice x 0) (centerLayer o)).trans
    (mul_le_mul_of_nonneg_left hB (by norm_num))
  change ‖u‖≤_
  conv_lhs => rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h (nominal_field_norm o)).trans_eq ?_)
  simp only [fieldBound,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
