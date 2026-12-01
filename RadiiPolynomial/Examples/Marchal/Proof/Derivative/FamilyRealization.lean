import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreGraphRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ProjectedDirections

/-! The physical scalar realization commutes with the bounded
observation and shift operators in the raw recurrence. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem scalarTimeEval_readback (t : ℝ) (x : FourierL1 sourceWeight) :
    scalarTimeEval t x=realization (toRealSeq x) t := by
  unfold scalarTimeEval realization
  rw [liftAlgHom_apply,liftCLM_apply]
  rfl

theorem scalarRealization_readback (θ t : ℝ) (x : Family) :
    scalarRealization θ t x=realization (toRealSeq (partialEval θ x)) t := by
  change scalarTimeEval t ((partialEvalAlg θ).toContinuousLinearMap x)=_
  rw [partialEvalAlg_readback,scalarTimeEval_readback]

theorem norm_scalarTimeEval_le (t : ℝ) (x : FourierL1 sourceWeight) :
    ‖scalarTimeEval t x‖≤‖x‖ := by
  unfold scalarTimeEval
  exact (norm_liftAlgHom_apply_le _ _ _ _ _ x).trans_eq (one_mul _)

theorem norm_scalarRealization_le (θ t : ℝ) (x : Family) :
    ‖scalarRealization θ t x‖≤‖x‖ := by
  change ‖scalarTimeEval t ((partialEvalAlg θ).toContinuousLinearMap x)‖≤_
  rw [partialEvalAlg_readback]
  refine (norm_scalarTimeEval_le _ _).trans ?_
  simpa only [one_mul] using (partialEval θ).le_of_opNorm_le (norm_partialEval_le θ) x

theorem scalarRealization_real_error (θ t : ℝ) (x c : Family) :
    |(scalarRealization θ t x).re-(scalarRealization θ t c).re|≤‖x-c‖ := by
  change |(scalarRealization θ t x-scalarRealization θ t c).re|≤_
  rw [←map_sub]
  exact (Complex.abs_re_le_norm _).trans (norm_scalarRealization_le θ t (x-c))

theorem scalarRealization_atom (θ t : ℝ) (k n : ℤ) :
    scalarRealization θ t (single (k,n) 1)=phase θ n*phase t k := by
  change scalarTimeEval t ((partialEvalAlg θ).toContinuousLinearMap (single (k,n) 1))=_
  rw [partialEvalAlg_readback,partialEval_atom,single_smul,map_smul]
  have h : scalarTimeEval t (single k (1:ℂ))=phase t k := by
    rw [scalarTimeEval,liftAlgHom_single]
  rw [h]
  rfl

theorem phase_additive_time (t u : ℝ) (k : ℤ) : phase (t+u) k=phase t k*phase u k := by
  unfold phase
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem scalarRealization_timeShift (θ t u : ℝ) (x : Family) :
    scalarRealization θ t (timeShift u x)=scalarRealization θ (t+u) x := by
  let L := (scalarRealization θ t).toContinuousLinearMap.comp (timeShift u)
  let R := (scalarRealization θ (t+u)).toContinuousLinearMap
  have h : L=R := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change scalarRealization θ t (timeShift u (single (k,n) 1))=
      scalarRealization θ (t+u) (single (k,n) 1)
    rw [timeShift,diagCLM_single,mul_one,single_smul,map_smul,
      scalarRealization_atom,scalarRealization_atom,phase_additive_time,smul_eq_mul]
    ring
  exact DFunLike.congr_fun h x

theorem scalarRealization_timeReflect (θ t : ℝ) (x : Family) :
    scalarRealization θ t (timeReflect x)=scalarRealization θ (-t) x := by
  let L := (scalarRealization θ t).toContinuousLinearMap.comp timeReflect.toContinuousLinearMap
  let R := (scalarRealization θ (-t)).toContinuousLinearMap
  have h : L=R := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change scalarRealization θ t (timeReflect (single (k,n) 1))=
      scalarRealization θ (-t) (single (k,n) 1)
    rw [timeReflect_unit,scalarRealization_atom,scalarRealization_atom]
    unfold phase
    push_cast
    ring_nf
  exact DFunLike.congr_fun h x

theorem scalarRealization_atTimeZero (θ t : ℝ) (x : Family) :
    scalarRealization θ t (atTimeZero x)=scalarRealization θ 0 x := by
  let O : Family→L[ℂ] Family :=
    (embSnd timeWeight parameterWeight).toContinuousLinearMap.comp timeZero.toContinuousLinearMap
  let L := (scalarRealization θ t).toContinuousLinearMap.comp O
  let R := (scalarRealization θ 0).toContinuousLinearMap
  have h : L=R := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change scalarRealization θ t (atTimeZero (single (k,n) 1))=
      scalarRealization θ 0 (single (k,n) 1)
    rw [atTimeZero_single,scalarRealization_atom,scalarRealization_atom]
    simp [phase]
  exact DFunLike.congr_fun h x

theorem rawEvolution_row (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (j : Fin 10) (hj : 3 ≤ j.val) :
    derivativeRows x (tailSwap j)=timeDeriv (x j) := by
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals rfl

theorem physical_evolution_of_raw_zero (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (j : Fin 10) (hj : 3 ≤ j.val)
    (θ t : ℝ) :
    HasDerivAt (fun s => scalarRealization θ s (x j))
      (-scalarRealization θ t (lowerOrder x (tailSwap j))) t := by
  obtain ⟨d,hd,hDeriv⟩ := physical_derivative_of_raw_zero x hx j hj θ t
  have hd' : d = -lowerOrder x (tailSwap j) := by
    apply ext_toRealSeq
    funext p
    rw [hd,toRealSeq_neg,Pi.neg_apply,←rawEvolution_row x j hj]
    exact eq_neg_of_add_eq_zero_left (hx (tailSwap j) p)
  have hF : (fun s => scalarRealization θ s (x j))=
      realization (toRealSeq (partialEval θ (x j))) := by
    funext s
    exact scalarRealization_readback θ s (x j)
  rw [hF,←map_neg,←hd',scalarRealization_readback]
  exact hDeriv

theorem rawAnchor_zero (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (i : Fin 10) (hi : i.val<3) :
    lowerOrder x i=0 := by
  apply ext_toRealSeq
  funext p
  have hh := hx i p
  unfold rawResidual at hh
  fin_cases i <;> norm_num [Fin.isValue] at hi
  all_goals simpa [derivativeRows,toRealSeq_zero] using hh

theorem physical_u3_anchor (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (θ : ℝ) :
    scalarRealization θ 0 (x 5)=1 := by
  have h := congrArg (fun b : Family => scalarRealization θ 0 b)
    (rawAnchor_zero x hx 0 (by decide))
  change scalarRealization θ 0 (atTimeZero (x 5)-1)=scalarRealization θ 0 0 at h
  rw [map_sub,map_one,map_zero,scalarRealization_atTimeZero] at h
  exact sub_eq_zero.mp h


theorem scalarRealization_delta (θ t s : ℝ) (f : Family) :
    scalarRealization θ t (delta s f) =
      scalarRealization θ t f-scalarRealization θ (t+s*angle) f := by
  rw [delta,map_sub,scalarRealization_timeShift]

theorem physical_u1_mean (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (θ : ℝ) :
    (∫ t in (0:ℝ)..(2*Real.pi),(scalarRealization θ t (x 3)).re)=0 := by
  have hRaw : timeMean (x 3)=0 := rawAnchor_zero x hx 1 (by decide)
  have hSelect : selectTime 0 (timeMean (x 3))=selectTime 0 (x 3) := by
    apply ext_toRealSeq
    funext n
    rw [selectTime_coeff,selectTime_coeff,timeMean,toRealSeq_diagCLM]
    simp
  have hCoeff : toRealSeq (partialEval θ (x 3)) 0=0 := by
    rw [partialEval_coefficient,←hSelect,hRaw,map_zero,map_zero]
  have hF : (fun t => (scalarRealization θ t (x 3)).re)=
      realRealization (toRealSeq (partialEval θ (x 3))) := by
    funext t
    rw [scalarRealization_readback,realRealization]
  rw [hF,integral_realRealization
    (WeightedLp.Bilateral.summable_norm_toRealSeq sourceWeight _),hCoeff]
  simp

theorem physical_kinematics (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (i : Fin 3) (θ t : ℝ) :
    HasDerivAt (fun s => scalarRealization θ s (x ⟨i.val+3,by omega⟩))
      (scalarRealization θ t (x ⟨i.val+6,by omega⟩)) t := by
  let j : Fin 10 := ⟨i.val+3,by omega⟩
  have hj : 3 ≤ j.val := by dsimp [j]; omega
  have he := physical_evolution_of_raw_zero x hx j hj θ t
  have hL : lowerOrder x (tailSwap j) = -x ⟨i.val+6,by omega⟩ := by
    fin_cases i <;> rfl
  rwa [hL,map_neg,neg_neg] at he


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
