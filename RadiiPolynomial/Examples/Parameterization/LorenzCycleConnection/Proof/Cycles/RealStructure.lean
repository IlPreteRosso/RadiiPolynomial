import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.LorenzEquation

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped ComplexConjugate
noncomputable section

def reflSlot : Slot → Slot
  | .frequency => .frequency | .rate => .rate | .mode n j k => .mode n j (-k)

@[simp] theorem refl_twice (p : Slot) : reflSlot (reflSlot p)=p := by cases p <;> simp [reflSlot]
theorem refl_eq {p q : Slot} : reflSlot p=q ↔ p=reflSlot q := by
  constructor <;> intro h
  · rw [←h,refl_twice]
  · rw [h,refl_twice]

variable (v : Slot → ℝ) [PosWeight v] (hv : ∀ p, v (reflSlot p)=v p)
include hv in
private theorem perm_cost (p : Slot) :
    ‖(lpOneAlg.single (reflSlot p) (1:ℂ):Weighted v)‖ ≤
      1*FiberTrivialization.weight (E:=WeightedScalar ℂ v) p := by
  simp [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,hv]

def permute : Weighted v →L[ℂ] Weighted v := lpOneAlg.liftCLM
  (fun p => lpOneAlg.single (reflSlot p) (1:ℂ)) 1 (perm_cost v hv)

theorem permute_at (x : Weighted v) (p : Slot) :
    lpOneAlg.toRealSeq (permute v hv x) p = lpOneAlg.toRealSeq x (reflSlot p) := by
  let f := (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ v) p).comp (permute v hv)
  have he : f=lpOneAlg.coeffCLM (E:=WeightedScalar ℂ v) (reflSlot p) := by
    apply lpOneAlg.continuousLinearMap_ext;intro j
    simp [f,permute,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,refl_eq]
  exact DFunLike.congr_fun he x

def mirror : Weighted v →L⋆[ℂ] Weighted v :=
  (permute v hv).comp (lpOneAlg.coeffConj (𝕜:=ℂ) (E:=WeightedScalar ℂ v)).toContinuousLinearEquiv.toContinuousLinearMap

theorem mirror_at (x : Weighted v) (p : Slot) :
    lpOneAlg.toRealSeq (mirror v hv x) p = conj (lpOneAlg.toRealSeq x (reflSlot p)) := by
  change lpOneAlg.toRealSeq (permute v hv (lpOneAlg.coeffConj x)) p=_
  rw [permute_at,lpOneAlg.toRealSeq_coeffConj]

theorem mirror_atom (p : Slot) :
    mirror v hv (lpOneAlg.single p 1)=lpOneAlg.single (reflSlot p) 1 := by
  apply lpOneAlg.ext_toRealSeq;funext q
  rw [mirror_at,lpOneAlg.toRealSeq_single,lpOneAlg.toRealSeq_single]
  by_cases h:reflSlot q=p <;> simp [h,←refl_eq]

theorem mirror_involutive (x : Weighted v) : mirror v hv (mirror v hv x)=x := by
  apply lpOneAlg.ext_toRealSeq;funext p
  simp [mirror_at]

theorem mirror_le (x : Weighted v) : ‖mirror v hv x‖ ≤ ‖x‖ := by
  have hp : ‖permute v hv‖ ≤ 1 := lpOneAlg.norm_liftCLM_le _ _ zero_le_one
  change ‖permute v hv (lpOneAlg.coeffConj x)‖ ≤ _
  exact ((permute v hv).le_opNorm _).trans (by
    rw [LinearIsometryEquiv.norm_map];simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg x))

theorem w_reflect (p : Slot) : w (reflSlot p)=w p := by cases p <;> simp [reflSlot,w,geom]
theorem weak_reflect (p : Slot) : weak (reflSlot p)=weak p := by cases p <;> simp [reflSlot,weak,degree,w,geom]

abbrev mirrorX := mirror w w_reflect
abbrev mirrorY := mirror weak weak_reflect

include hv in
theorem semilinear_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : Weighted v →L⋆[ℂ] V} (he : ∀ p, f (lpOneAlg.single p 1)=g (lpOneAlg.single p 1)) : f=g := by
  let m := mirror v hv
  have e : f.comp m = g.comp m := by
    apply lpOneAlg.continuousLinearMap_ext
    intro p
    simp [m,mirror_atom,he]
  ext x
  have eq := DFunLike.congr_fun e (m x)
  simpa only [ContinuousLinearMap.comp_apply,m,mirror_involutive] using eq

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
