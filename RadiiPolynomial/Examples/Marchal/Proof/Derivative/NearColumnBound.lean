import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DirectionHighSplit
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearHeadNorm
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionSound
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearTailCertificates
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailFirst
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailBlock142
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailBlock284
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailBlock426

/-! The complete near defect on the marked time directions includes both
the signed archived head and the shifted inverse tail. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

theorem norm_checkedNearTail (q : Fin nearColumnCount) :
    ‖actualTail (roundedRawDerivative (nearDirection q))‖ ≤
      (89/200:ℝ)*nearWeight q := by
  have h (s count c : ℕ) (hc : c<count) (hcheck : nearWindowTailCheck s count=true)
      (hq : q.val=s+c) : ‖actualTail (roundedRawDerivative (nearDirection q))‖ ≤
        (89/200:ℝ)*nearWeight q := by
    have ht := nearTail_checkAt s count c hc hcheck q hq 0
    unfold nearDirection
    with_reducible exact ht
  by_cases h0 : q.val<142
  · exact h 0 142 q.val h0 tail0Bound (Nat.zero_add _).symm
  by_cases h1 : q.val<284
  · exact h 142 142 (q.val-142) (by omega)
      tailBound142 (by omega)
  by_cases h2 : q.val<426
  · exact h 284 142 (q.val-284) (by omega)
      tailBound284 (by omega)
  have hq := q.isLt
  change q.val<566 at hq
  exact h 426 140 (q.val-426) (by omega)
    tailBound426 (by omega)

theorem roundedDefect_split (x : Ambient) (u : Head)
    (h : x-highCLM x=expand u) :
    roundedDefect x =
      expand (u-archivedHeadApply (compress (roundedRawDerivative x)))-
        actualTail (roundedRawDerivative x) := by
  unfold roundedDefect roundedStepDerivative
  rw [sub_apply,ContinuousLinearMap.id_apply,add_apply,ContinuousLinearMap.comp_apply]
  generalize roundedRawDerivative x = d
  rw [sourceReturn_readback]
  have ht : WithLp.toLp 1 (archivedMatrix.mulVec (compress d).ofLp) =
    archivedHeadApply (compress d) := rfl
  rw [ht,map_sub]
  rw [show x-(highCLM x+(expand (archivedHeadApply (compress d))+actualTail d))=
    (x-highCLM x)-expand (archivedHeadApply (compress d))-actualTail d by abel]
  rw [h]

private theorem norm_roundedDefect_near_of_parts (x : Ambient) (u : Head) (W : ℝ)
    (hw : 1≤W) (hPin : x-highCLM x=expand u)
    (hHead : ‖u-archivedHeadApply (compress (roundedRawDerivative x))‖≤(251/1000:ℝ)*W)
    (hTail : ‖actualTail (roundedRawDerivative x)‖≤(89/200:ℝ)*W) :
    ‖roundedDefect x‖≤(699/1000:ℝ)*W := by
  rw [roundedDefect_split x u hPin]
  let h := u-archivedHeadApply (compress (roundedRawDerivative x))
  have hE : ‖expand h‖≤‖h‖ := by
    simpa only [one_mul] using expand.le_of_opNorm_le norm_expand_le h
  have hH : ‖expand h‖≤(251/1000:ℝ)*W := hE.trans hHead
  refine (norm_sub_le (expand h) (actualTail (roundedRawDerivative x))).trans ?_
  refine (add_le_add hH hTail).trans ?_
  linarith

theorem near_column_defect
    (s count : ℕ) (text : String)
    (hInput : inputWitnessCheck (groupsInWindow s count) s count text=true)
    (hHead : checkedShard s count text=true)
    (hReflection : inputReflectionCheck (groupsInWindow s count) s count=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c) :
    ‖roundedDefect (nearDirection q)‖ ≤ (699/1000:ℝ)*nearWeight q := by
  have hRef := headNumerator_checked_reflection s count hReflection c hc q hq
  have hh := norm_archivedHeadDefect_near s count text hInput hHead c hc q hq hRef
  rw [rawHeadColumn_apply] at hh
  exact norm_roundedDefect_near_of_parts (nearDirection q) (headDirectionMask q.val)
    (nearWeight q) (nearWeight_ge_one q) (normed_near_principal q) hh (norm_checkedNearTail q)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
