import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DerivativeModes

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial
noncomputable section
attribute [local simp] lpOneAlg.toRealSeq_zero

private theorem scalar_argument (b : Fin 2) (c : Fin 3) (l : ℤ) (p : Slot)
    (hp : p=.frequency ∨ p=.rate) :
    (rowCoeff (.mode b c l)).comp (quadratic.flip (stateAtom p) + quadratic (stateAtom p)) =
      (if p=.frequency then Complex.I*(l:ℂ) else (b.val:ℂ)) • stateCoeff (.mode b c l) := by
  apply lpOneAlg.continuousLinearMap_ext
  intro q
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,map_add,quadratic_single]
  rcases hp with rfl|rfl <;> cases q with
  | frequency | rate => simp [rowCoeff,stateCoeff,atom,select,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
  | mode a i k =>
    by_cases h : Slot.mode b c l=Slot.mode a i k
    · obtain ⟨rfl,rfl,rfl⟩ := (by simpa only [Slot.mode.injEq] using h : b=a ∧ c=i ∧ l=k)
      simp [rowCoeff,stateCoeff,atom,select,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
    · simp [rowCoeff,stateCoeff,atom,select,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,h]

private theorem no_scalar_output (p q s : Slot) (hs : s=.frequency ∨ s=.rate) :
    rowCoeff s (atom p q)=0 := by
  rcases hs with rfl|rfl <;> cases p <;> cases q <;>
    simp [rowCoeff,atom,select,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single] <;>
    split_ifs <;> simp [lpOneAlg.toRealSeq_single]

private theorem no_scalar_deriv (p q : Slot) (hq : q=.frequency ∨ q=.rate) :
    (rowCoeff q).comp (quadratic.flip (stateAtom p) + quadratic (stateAtom p))=0 := by
  apply lpOneAlg.continuousLinearMap_ext
  intro s
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,map_add,quadratic_single,
    no_scalar_output _ _ _ hq,zero_add,zero_apply]

theorem scalar_input_entry (o : Label) (p : Slot) (hp : p=.frequency ∨ p=.rate) (b : Fin 2) (c : Fin 3) (l : ℤ) :
    rowCoeff (.mode b c l) (rawJac o (stateAtom p)) =
      (if p=.frequency then Complex.I*(l:ℂ) else (b.val:ℂ)) *
      ((fieldAt (center o) b c l:ℂ)/(scale:ℂ)) := by
  have hh := DFunLike.congr_fun (scalar_argument b c l p hp) (centerState o)
  simp only [ContinuousLinearMap.comp_apply,add_apply,map_add,ContinuousLinearMap.flip_apply,
    smul_apply,smul_eq_mul,center_field] at hh
  have hz : rowCoeff (.mode b c l) ((gaugeLinear o) (stateAtom p))=0 := by
    simp [gaugeLinear,add_apply,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_add,
      lpOneAlg.toRealSeq_smul,lpOneAlg.toRealSeq_single,ContinuousLinearMap.smulRight_apply]
  have hc : linearMode p=0 := by rcases hp with rfl|rfl <;> rfl
  simp only [rawJac,quadDeriv,add_apply,map_add,ContinuousLinearMap.flip_apply,modeLinear_single,hz,hc,
    zero_add,hh]

def gaugeNum (g : Gauge) (p : Slot) : GI :=
  match indexOf p with
  | none => 0
  | some j => (if j.val=g.left then g.twice else 0) +
      (if j.val=g.right then ⟨g.twice.re,-g.twice.im⟩ else 0)

theorem marked_atom (i : Nat) (p : Slot) :
    markedCoeff i (stateAtom p) = if (indexOf p).map Fin.val=some i then 1 else 0 := by
  unfold markedCoeff
  by_cases hi : i<dim
  · simp only [dite_eq_left hi,stateAtom,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
    cases h : indexOf p with
    | some j =>
      rw [←slot_index h]
      simp [slot_inj.eq_iff,Fin.ext_iff,eq_comm]
    | none =>
      have hn : slotOf ⟨i,hi⟩≠p := by rintro rfl;rw [index_slot] at h;contradiction
      simp [hn]
  · simp only [dite_eq_right hi,zero_apply]
    cases he : indexOf p with
    | none => simp
    | some j => have hn : j.val≠i := by omega
                simp [hn]

theorem gauge_atom (g : Gauge) (p : Slot) :
    observeGauge g (stateAtom p) = (gaugeNum g p:ℂ)/2 := by
  simp only [observeGauge,add_apply,smul_apply,smul_eq_mul,marked_atom]
  cases h : indexOf p with
  | none => simp [gaugeNum,h]
  | some j =>
    simp only [gaugeNum,h,Option.map_some,Option.some.injEq]
    split_ifs <;> simp [add_div]

theorem scalar_output_entry (o : Label) (p q : Slot) (hq : q=.frequency ∨ q=.rate) :
    rowCoeff q (rawJac o (stateAtom p)) =
      (gaugeNum (gauges o)[if q=.frequency then 0 else 1]! p:ℂ)/2 := by
  have hh := DFunLike.congr_fun (no_scalar_deriv p q hq) (centerState o)
  simp only [ContinuousLinearMap.comp_apply,add_apply,map_add,ContinuousLinearMap.flip_apply,zero_apply] at hh
  have hc : rowCoeff q (linearMode p)=0 := by
    rcases hq with rfl|rfl <;> cases p <;>
      simp [linearMode,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,map_sum]
  simp only [rawJac,quadDeriv,add_apply,map_add,ContinuousLinearMap.flip_apply,modeLinear_single,hc,zero_add]
  rw [add_assoc,hh,add_zero]
  rcases hq with rfl|rfl <;>
    simp [gaugeLinear,add_apply,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_add,
      lpOneAlg.toRealSeq_smul,lpOneAlg.toRealSeq_single,ContinuousLinearMap.smulRight_apply,gauge_atom]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
