import RadiiPolynomial.Examples.Marchal.Proof.Derivative.MultiplierBounds
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupModels

/-! Per-multiplier far-input estimates, including the anchor observations.
The output head and returned tail are measured separately. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def modeCost (g : MultiplierTable) (cost : ℤ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*g.k+1),
    (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*cost ((k:ℤ)-g.k)

theorem far_identityHead (g : MultiplierTable) (h : geometryCheck g)
    (hn : modeBudgetCheck g=true) (f : Family) :
    ‖headProject (groupValue g*farProject f)‖ ≤
      modeCost g headFarGain*‖f‖ :=
  (headProject.comp ((mulLeftCLM (groupValue g)).comp farProject)).le_of_opNorm_le
    (far_group_head g h hn) f

theorem far_identityTail (g : MultiplierTable) (h : geometryCheck g)
    (hn : modeBudgetCheck g=true) (f : Family) :
    ‖tailDiag (groupValue g*farProject f)‖ ≤
      modeCost g weightedTailGain*‖f‖ :=
  (tailDiag.comp ((mulLeftCLM (groupValue g)).comp farProject)).le_of_opNorm_le
    (far_group_tail g h hn) f

theorem norm_embedded_parameter_le (z : Parameters) :
    ‖embSnd timeWeight parameterWeight z‖ ≤ ‖z‖ := by
  unfold embSnd
  calc
    _ ≤ timeWeight 0*‖z‖ := norm_liftAlgHom_apply_le _ _ _ _ _ z
    _ = _ := by simp [timeWeight]

theorem atZero_far_norm (f : Family) :
    ‖atZeroHom (farProject f)‖≤(timeWeight 141)⁻¹*‖f‖ := by
  change ‖embSnd timeWeight parameterWeight (timeZero (farProject f))‖≤_
  exact (norm_embedded_parameter_le _).trans
    ((timeZero.toContinuousLinearMap.comp farProject).le_of_opNorm_le norm_far_timeZero f)

theorem far_zeroHead (g : MultiplierTable) (h : geometryCheck g)
    (hn : modeBudgetCheck g=true) (f : Family) :
    ‖headProject (groupValue g*atZeroHom (farProject f))‖ ≤
      modeCost g timeWeight*(timeWeight 141)⁻¹*‖f‖ := by
  have hh (v : Family) : ‖headProject v‖≤‖v‖ := by
    simpa only [one_mul] using headProject.le_of_opNorm_le norm_headProject_le v
  refine (hh _).trans ((norm_mul_le _ _).trans ?_)
  have hnorm : ‖groupValue g‖≤modeCost g timeWeight := groupValue_norm g h hn
  exact (mul_le_mul hnorm (atZero_far_norm f) (norm_nonneg _)
    ((norm_nonneg _).trans hnorm)).trans_eq (by ring)

theorem groupEmb_of_zero_time (g : MultiplierTable) (h : geometryCheck g) (hk : g.k=0) :
    groupValue g = embSnd timeWeight parameterWeight
      (paramSynth g.n (fun n => coeffValue g (0,n))) := by
  rw [groupValue_synthesis g h,hk,embed_paramSynth]
  apply ext_toRealSeq
  funext p
  rw [rectangle_coeff,rectangle_coeff]
  by_cases hp : indexed 0 g.n p
  · rw [ite_eq_left hp,ite_eq_left hp]
    have he := ((indexed_iff_abs _ _ _).mp hp).1
    have hzero : p.1=0 := by simpa using he
    have hp' : p=(0,p.2) := Prod.ext hzero rfl
    exact congrArg (coeffValue g) hp'
  · simp [hp]

theorem tail_embedded_zero (z : Parameters) :
    tailDiag (embSnd timeWeight parameterWeight z)=0 := by
  have h : tailDiag.comp (embSnd timeWeight parameterWeight).toContinuousLinearMap = 0 := by
    apply continuousLinearMap_ext
    intro k
    change tailDiag (embSnd timeWeight parameterWeight (single k (1:ℂ)))=0
    rw [embSnd_single,tailDiag,diagCLM_single]
    have hz : tailSymbol 0=0 := by simp [tailSymbol]
    rw [hz,zero_mul,single_smul (0,k),zero_smul]
  exact DFunLike.congr_fun h z

theorem far_zeroTail (g : MultiplierTable) (h : geometryCheck g) (hk : g.k=0) (f : Family) :
    tailDiag (groupValue g*atZeroHom (farProject f))=0 := by
  rw [groupEmb_of_zero_time g h hk]
  change tailDiag (embSnd timeWeight parameterWeight _ * embSnd timeWeight parameterWeight _)=0
  rw [← map_mul]
  exact tail_embedded_zero _

theorem head_mean (f : Family) : timeMean (headProject f)=timeMean f := by
  apply ext_toRealSeq
  funext p
  simp only [timeMean,headProject,toRealSeq_diagCLM]
  by_cases h : p.1=0 <;> simp [h]

theorem far_average_zero (g : MultiplierTable) (h : geometryCheck g)
    (hn : modeBudgetCheck g=true) (hk : g.k=0) (f : Family) :
    timeMean (groupValue g*farProject f)=0 := by
  have h0 : modeCost g headFarGain=0 := by
    unfold modeCost
    rw [hk]
    simp [headFarGain]
  have h1 := far_identityHead g h hn f
  rw [h0,zero_mul] at h1
  have hh : headProject (groupValue g*farProject f)=0 := norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
  rw [← head_mean (groupValue g*farProject f),hh,map_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
