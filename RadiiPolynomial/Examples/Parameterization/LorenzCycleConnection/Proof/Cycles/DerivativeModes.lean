import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DerivativeRows

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section

theorem center_field (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    stateCoeff (.mode n j k) (centerState o) = (fieldAt (center o) n j k:ℂ)/(scale:ℂ) := by
  rw [stateCoeff,lpOneAlg.coeffCLM_apply]
  by_cases hk : k.natAbs≤100
  · have hi : sourceIndex n j k < dim := by unfold dim sourceIndex;have hn:=n.isLt;have hj:=j.isLt;omega
    let i : Fin dim := ⟨_,hi⟩
    have he : indexOf (.mode n j k)=some i := by simp [indexOf,hk,i]
    rw [←slot_index he, center_head_coeff]
    simp [i,fieldAt,n.isLt,j.isLt,hk,coord]
  · rw [center_tail_coeff _ _ (index_none_mode.mpr (by omega))]
    simp [fieldAt,hk]

private theorem center_scalar_data (o : Label) :
    coord (center o) 1206 = (frequency (center o) : GI) ∧
      coord (center o) 1207 = (exponent (center o) : GI) := by
  cases o <;> native_decide

attribute [local irreducible] frequency exponent center coord

theorem center_frequency (o : Label) :
    stateCoeff .frequency (centerState o) = (frequency (center o):ℂ)/(scale:ℂ) := by
  let i : Fin dim := ⟨1206,by decide⟩
  have he : slotOf i=.frequency := by decide +kernel
  rw [stateCoeff,lpOneAlg.coeffCLM_apply,←he,center_head_coeff]
  change (coord (center o) 1206:ℂ)/_ = _
  rw [(center_scalar_data o).1,map_intCast]

theorem center_rate (o : Label) :
    stateCoeff .rate (centerState o) = (exponent (center o):ℂ)/(scale:ℂ) := by
  let i : Fin dim := ⟨1207,by decide⟩
  have he : slotOf i=.rate := by decide +kernel
  rw [stateCoeff,lpOneAlg.coeffCLM_apply,←he,center_head_coeff]
  change (coord (center o) 1207:ℂ)/_ = _
  rw [(center_scalar_data o).2,map_intCast]

theorem tailSymbol_eq (o : Label) (n : Fin 2) (k : Int) :
    tailSymbol (center o) n k = Complex.I*(k:ℂ)*stateCoeff .frequency (centerState o) +
      (n.val:ℂ)*stateCoeff .rate (centerState o) := by
  rw [center_frequency,center_rate]
  apply Complex.ext <;> simp [tailSymbol,Complex.div_natCast_re,Complex.div_natCast_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem constant_linear_coeff (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    rowCoeff (.mode b c l) (linearMode (.mode n j k)) =
      if n=b ∧ k=l then (linearEntry c j:ℂ)/6 else 0 := by
  simp only [linearMode,map_sum,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,Slot.mode.injEq]
  by_cases hn : n=b <;> by_cases hk : k=l <;> simp [hn,hk,eq_comm]

private theorem gauge_mode_zero (o : Label) (x : State) (b : Fin 2) (c : Fin 3) (l : Int) :
    rowCoeff (.mode b c l) (gaugeLinear o x) = 0 := by
  simp [gaugeLinear,add_apply,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_add,
    lpOneAlg.toRealSeq_smul,lpOneAlg.toRealSeq_single,ContinuousLinearMap.smulRight_apply]

private def interactionSample {K : Type*} [Zero K] [Neg K] (f : Fin 3 → K) (j c : Fin 3) : K :=
  match j.val,c.val with
  | 0,1 => f 2 | 2,1 => f 0 | 0,2 => -f 1 | 1,2 => -f 0 | _,_ => 0

private def sampled (v : Array GI) (n b : Fin 2) (j c : Fin 3) (m : Int) : GI :=
  if n.val≤b.val then interactionSample (fun i => fieldAt v (b.val-n.val) i m) j c else 0

private theorem int_split (v : Array GI) (n b : Fin 2) (j c : Fin 3) (m : Int) :
    Joff v n j b c m =
    (if n.val=b.val ∧ m=0 then (linearEntry c j:GI)*(scale:GI) else 0) + 6*sampled v n b j c m := by
  by_cases hn : n.val≤b.val <;>
    fin_cases j <;> fin_cases c <;>
      simp [Joff,sampled,interactionSample,hn] <;> ring

private theorem shifted_center (o : Label) (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    shiftedCovector n j k b c l (centerState o) = (sampled (center o) n b j c (l-k):ℂ)/(scale:ℂ) := by
  by_cases hn : n.val≤b.val
  · simp only [shiftedCovector,dite_eq_left hn,sum_apply,smul_apply,smul_eq_mul,center_field]
    fin_cases j <;> fin_cases c <;> simp [pairFactor,sampled,hn,interactionSample,neg_div]
  · simp [shiftedCovector,sampled,hn]

private theorem off_numerator (o : Label) (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    (if n=b ∧ k=l then (linearEntry c j:ℂ)/6 else 0) +
      shiftedCovector n j k b c l (centerState o) =
      (Joff (center o) n j b c (l-k):ℂ)/(jacDen:ℂ) := by
  rw [int_split,shifted_center]
  have hn : n.val=b.val ↔ n=b := Fin.ext_iff.symm
  have hk : l-k=0 ↔ k=l := by omega
  simp only [hn,hk,map_add,map_mul,map_ofNat]
  by_cases h : n=b ∧ k=l <;>
    simp only [h,true_and,ite_true,ite_false,map_mul,map_intCast,map_natCast,map_zero,zero_add,jacDen,Nat.cast_mul,Nat.cast_ofNat]
    <;> field_simp [show (scale:ℂ)≠0 by norm_num [scale]]

def rawJac (o : Label) : State →L[ℂ] Rows :=
  quadDeriv (modeLinear+gaugeLinear o) quadratic (centerState o)

theorem raw_mode_entry (o : Label) (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    rowCoeff (.mode b c l) (rawJac o (stateAtom (.mode n j k))) =
      (if n=b ∧ j=c ∧ k=l then tailSymbol (center o) n k else 0) +
      (Joff (center o) n j b c (l-k):ℂ)/(jacDen:ℂ) := by
  have hh := DFunLike.congr_fun (mode_quadratic_column n b j c k l) (centerState o)
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,map_add] at hh
  unfold rawJac quadDeriv
  simp only [add_apply,map_add,ContinuousLinearMap.flip_apply,modeLinear_single,gauge_mode_zero,
    add_zero,constant_linear_coeff]
  rw [add_assoc,hh]
  unfold driftCovector
  by_cases h : n=b ∧ j=c ∧ k=l
  · simp only [ite_eq_left h,add_apply,smul_apply,smul_eq_mul,←tailSymbol_eq]
    rw [← off_numerator o n b j c k l]
    abel
  · simp only [ite_eq_right h,zero_apply,zero_add]
    exact off_numerator o n b j c k l

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
