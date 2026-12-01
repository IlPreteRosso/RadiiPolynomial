import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupSemantics
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupNorms
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitness

/-! Read back one grouped time-column contribution at the literal
carrier. The selected Fourier shift, anchor observation and delay symbol
match the finite numerical witness. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def modeAction (f : Factor) (k : ℤ) : ℤ :=
  match f with | .reflected _ => -k | _ => k

def phaseAction (f : Factor) (k : ℤ) : ℂ :=
  match f with | .delay s _ => roundedSymbol s k | _ => 1

theorem project_inject (i j : Fin 10) (f : Family) :
    rowProject i (injectL j f) = if i=j then f else 0 := by
  rw [injectL_apply]
  change (PiLp.single 1 j f : Ambient) i = _
  simp [PiLp.single_apply]

theorem factor_atom {f : Factor} {j : Fin 10} (hf : inputRow f=some j)
    (k n : ℤ) (c : ℂ) :
    factorLinear roundedDelta f (injectL j (single (k,n) c)) =
      single (modeAction f k,n) (phaseAction f k*c) := by
  cases f with
  | frequency => simp [inputRow] at hf
  | state l =>
    have hl : l=j := Option.some.inj hf
    subst l
    simp only [factorLinear,modeAction,phaseAction,project_inject,one_mul,ite_true]
  | delay s l =>
    have hl : l=j := Option.some.inj hf
    subst l
    simp only [factorLinear,ContinuousLinearMap.comp_apply,project_inject,ite_true,
      modeAction,phaseAction,roundedDelta]
    rw [diagCLM_single]
  | reflected l =>
    have hl : l=j := Option.some.inj hf
    subst l
    simp only [factorLinear,ContinuousLinearMap.comp_apply,project_inject,ite_true,
      modeAction,phaseAction,one_mul,ContinuousAlgHom.coe_toContinuousLinearMap]
    rw [single_smul (k,n) c,map_smul,timeReflect,autMap_single,←single_smul]
    rfl

theorem atZero_single (k n : ℤ) (a : ℂ) :
    atZeroHom (single (k,n) a) = single (0,n) a := atTimeZero_single (k,n) a

theorem groupValue_support (g : MultiplierTable) {p : ℤ×ℤ} (h : geometryCheck g)
    (hs : ¬indexed g.k g.n p) : toRealSeq (groupValue g) p=0 := by
  rw [groupValue_synthesis g h,rectangle_coeff,ite_eq_right hs]

theorem groupAction_column (g : MultiplierTable) (hg : geometryCheck g)
    (hz : g.observation=.atZero → g.k=0) (hm : g.observation=.average → g.k=0)
    {j : Fin 10} (hj : inputRow g.factor=some j) (k l n : ℤ) (c : ℂ) :
    let z := selectedCoeff g g.read (modeAction g.factor k) l n
    toRealSeq (multiplierAction g.observation g.factor
        (injectL j (single (k,0) c)) (groupValue g)) (l,n) =
      (g.den:ℂ)⁻¹ * gauss z.1 z.2 * (phaseAction g.factor k*c) := by
  let m := modeAction g.factor k
  let a := phaseAction g.factor k*c
  have hcol := factor_atom hj k 0 c
  change factorLinear roundedDelta g.factor (injectL j (single (k,0) c)) =
    single (m,0) a at hcol
  rcases ho : g.observation with _ | _ | _
  · simp only [multiplierAction,ho,hcol,mulLeftCLM_apply,selectedCoeff]
    rw [mul_comm, toRealSeq_mul_single]
    change toRealSeq (groupValue g) (l-m,n-0) * a = _
    rw [sub_zero]
    unfold groupValue
    rw [group_coeff_data g hg]
  · simp only [multiplierAction,ho,hcol,atZero_single,mulLeftCLM_apply,selectedCoeff]
    rw [mul_comm,toRealSeq_mul_single]
    change toRealSeq (groupValue g) (l-0,n-0)*a = _
    rw [sub_zero,sub_zero]
    by_cases h : l=0
    · rw [ite_eq_left h,h]
      unfold groupValue
      rw [group_coeff_data g hg]
    · rw [ite_eq_right h]
      have hz' : ¬indexed g.k g.n (l,n) := by
        rw [hz ho, indexed_iff_abs]
        simpa using fun h' : l=0 ∧ n.natAbs≤g.n => h h'.1
      rw [groupValue_support g hg hz']
      simp [gauss]
  · simp only [multiplierAction,ho,hcol,ContinuousLinearMap.comp_apply,
      mulLeftCLM_apply,selectedCoeff]
    rw [timeMean,toRealSeq_diagCLM,mul_comm (single _ _ : Family),toRealSeq_mul_single]
    change (if l=0 then 1 else 0)* (toRealSeq (groupValue g) (l-m,n-0)*a) = _
    rw [sub_zero]
    by_cases h : l=0
    · rw [ite_eq_left h,one_mul]
      by_cases h0 : m=0
      · rw [ite_eq_left ⟨h,h0⟩,h,h0,sub_zero]
        unfold groupValue
        rw [group_coeff_data g hg]
      · rw [ite_eq_right (fun h' => h0 h'.2)]
        have ht : ¬indexed g.k g.n (l-m,n) := by
          rw [hm ho,indexed_iff_abs,h,zero_sub,Int.natAbs_neg]
          simpa using fun h' : m=0 ∧ n.natAbs≤g.n => h0 h'.1
        rw [groupValue_support g hg ht]
        simp [gauss]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h h'.1)]
      simp [gauss]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
