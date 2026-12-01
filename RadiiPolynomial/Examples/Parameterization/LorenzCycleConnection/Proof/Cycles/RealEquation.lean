import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealStructure

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped ComplexConjugate
noncomputable section
private theorem mirror_single (v : Slot → ℝ) [PosWeight v] (hv : ∀ p, v (reflSlot p)=v p)
    (p : Slot) (z : ℂ) : mirror v hv (lpOneAlg.single p z) = lpOneAlg.single (reflSlot p) (conj z) := by
  rw [lpOneAlg.single_smul p z,map_smulₛₗ,mirror_atom,lpOneAlg.single_smul (reflSlot p) (conj z)]

private theorem mirror_pair (p q : Slot) :
    mirrorY (atom p q) = atom (reflSlot p) (reflSlot q) := by
  cases p <;> cases q <;> simp [atom,select,reflSlot,mirror_single];
    split_ifs <;> simp [mirror_single,reflSlot] <;> ring_nf

private theorem mirror_quadratic_atom (p : Slot) (y : State) :
    mirrorY (quadratic (lpOneAlg.single p 1) y) =
      quadratic (lpOneAlg.single (reflSlot p) 1) (mirrorX y) := by
  let f := mirrorY.comp (quadratic (lpOneAlg.single p 1))
  let g := (quadratic (lpOneAlg.single (reflSlot p) 1)).comp mirrorX
  have e : f=g := by
    apply semilinear_ext w w_reflect;intro q
    simp only [f,g,ContinuousLinearMap.comp_apply,quadratic_single,mirror_atom,mirror_pair]
  exact DFunLike.congr_fun e y

theorem mirror_quadratic (x y : State) :
    mirrorY (quadratic x y)=quadratic (mirrorX x) (mirrorX y) := by
  let f := mirrorY.comp (quadratic.flip y)
  let g := (quadratic.flip (mirrorX y)).comp mirrorX
  have e : f=g := by
    apply semilinear_ext w w_reflect;intro p
    simp only [f,g,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,mirror_atom,mirror_quadratic_atom]
  exact DFunLike.congr_fun e x

private theorem mirror_linear_mode (x : State) : mirrorY (modeLinear x)=modeLinear (mirrorX x) := by
  have e : mirrorY.comp modeLinear=modeLinear.comp mirrorX := by
    apply semilinear_ext w w_reflect;intro p
    simp only [ContinuousLinearMap.comp_apply,modeLinear_single,mirror_atom]
    cases p with
    | frequency | rate => simp [linearMode,reflSlot]
    | mode n j k => simp [linearMode,reflSlot,map_sum,mirror_single,map_ofNat]
  exact DFunLike.congr_fun e x

def headRefl (i : Fin dim) : Fin dim := (indexOf (reflSlot (slotOf i))).getD ⟨0,by decide⟩
def barGI (z : GI) : GI := ⟨z.re,-z.im⟩

private theorem barGI_coe (z : GI) : (barGI z:ℂ) = conj (z:ℂ) := by
  rcases z with ⟨a,b⟩
  apply Complex.ext <;> simp only [barGI,GaussianInt.re_toComplex,GaussianInt.im_toComplex,Complex.conj_re,Complex.conj_im,Int.cast_neg]

private def RealData (o : Label) : Prop := ∀ i : Fin dim,
    slotOf (headRefl i)=reflSlot (slotOf i) ∧
    RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix.coord (center o) (headRefl i).val = barGI (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix.coord (center o) i.val)

private theorem real_data (o : Label) : RealData o := by unfold RealData;cases o <;> native_decide

theorem mirror_center (o : Label) : mirrorX (centerState o)=centerState o := by
  apply lpOneAlg.ext_toRealSeq;funext p
  rw [mirror_at]
  cases h : indexOf p with
  | some i =>
    rw [←slot_index h,←(real_data o i).1,center_head_coeff,center_head_coeff,(real_data o i).2,barGI_coe]
    simp
  | none =>
    have h' : indexOf (reflSlot p)=none := by
      cases h1 : indexOf (reflSlot p) with
      | none => rfl
      | some i =>
        have hp := congrArg reflSlot (slot_index h1)
        rw [refl_twice,←(real_data o i).1] at hp
        rw [←hp,index_slot] at h;contradiction
    simp [center_tail_coeff o _ h,center_tail_coeff o _ h']

private def Paired (g : Gauge) : Prop := g.left<dim ∧ g.right<dim ∧
  reflSlot (slotOf ⟨g.left%dim,Nat.mod_lt _ (by decide)⟩) =
    slotOf ⟨g.right%dim,Nat.mod_lt _ (by decide)⟩ ∧ g.twice=1

private theorem paired (o : Label) (i : Fin 2) : Paired (gauges o)[i.val]! := by
  cases o <;> fin_cases i <;> unfold Paired <;> native_decide

private theorem mirror_gauge (g : Gauge) (h : Paired g) (x : State) :
    observeGauge g (mirrorX x) = conj (observeGauge g x) := by
  obtain ⟨hl,hr,hm,hz⟩:=h
  simp only [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] at hm
  have hrev := congrArg reflSlot hm
  rw [refl_twice] at hrev
  simp [observeGauge,markedCoeff,hl,hr,hz,smul_apply,add_apply,smul_eq_mul,
    lpOneAlg.coeffCLM_apply,mirror_at,hm,←hrev,GaussianInt.toComplex_def',map_ofNat]
  ; ring

theorem mirror_lorenzRows (o : Label) (x : State) : mirrorY (lorenzRows o x)=lorenzRows o (mirrorX x) := by
  have h0 := mirror_gauge _ (paired o 0) x
  have h1 := mirror_gauge _ (paired o 1) x
  change observeGauge (gauges o)[0]! (mirrorX x)=_ at h0
  change observeGauge (gauges o)[1]! (mirrorX x)=_ at h1
  simp only [lorenzRows,quadMap,add_apply,map_add,mirror_quadratic,mirror_linear_mode,gaugeLinear,
    ContinuousLinearMap.smulRight_apply,map_smulₛₗ,reflSlot,h0,h1,gaugeConst,mirror_single]
  simp

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
