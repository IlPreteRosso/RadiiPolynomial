import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturn
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadCoordinates
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAtRaw
import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterState

/-! The concrete source inverse head maps parameter-even inputs to
the closed marked state. Its time parity comes from synthesis in the
actual archived row layout. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

set_option maxHeartbeats 1000000

def familyParamEven (f : Family) : Prop := ∀ k n : ℤ, toRealSeq f (k,-n) = toRealSeq f (k,n)

def parameterEven (f : Parameters) : Prop := ∀ n : ℤ, toRealSeq f (-n) = toRealSeq f n

def parameterReflect : Parameters →A[ℂ] Parameters :=
  autMap (AddEquiv.neg ℤ) (fun n => by
    rw [WeightedScalar.fiberTrivialization_weight, WeightedScalar.fiberTrivialization_weight])

theorem parameterReflect_coeff (f : Parameters) (n : ℤ) :
    toRealSeq (parameterReflect f) n = toRealSeq f (-n) := by
  let L : Parameters →L[ℂ] ℂ := (coeffCLM n).comp parameterReflect.toContinuousLinearMap
  have h : L = coeffCLM (-n) := by
    apply continuousLinearMap_ext
    intro k
    change toRealSeq (parameterReflect (single k (1:ℂ))) n =
      toRealSeq (single k (1:ℂ) : Parameters) (-n)
    rw [parameterReflect,autMap_single,toRealSeq_single,toRealSeq_single]
    have he : n = -k ↔ -n = k := by omega
    simp [he]
  exact DFunLike.congr_fun h f

theorem parameterEven_iff (f : Parameters) : parameterEven f ↔ parameterReflect f=f := by
  constructor
  · intro h
    apply ext_toRealSeq
    funext n
    rw [parameterReflect_coeff,h]
  · intro h n
    rw [←parameterReflect_coeff,h]

theorem compress_parameterEven (x : Ambient) (h : ∀ j : Fin 10, familyParamEven (x j)) (i : Fin activeRows) :
    parameterEven (compress x i) := by
  intro n
  rw [compress_projection,extractLane_coeff,extractLane_coeff,h,h]

theorem roundEntry_parameterEven (i j : Fin activeRows) : parameterEven (roundParamEntry i j) := by
  change parameterEven (paramSynth 20 (fun n =>
    let a := roundMatCoeff i j n
    (((a.1:ℂ)+I*(a.2:ℂ))/(scaleNat:ℂ))))
  intro n
  rw [paramSynth_coeff,paramSynth_coeff,Int.natAbs_neg]
  simp only [roundMatCoeff,Int.natAbs_neg]

theorem exactEntry_parameterEven (i j : Fin activeRows) : parameterEven (exactParamEntry i j) := by
  change parameterEven (paramSynth 20 (fun n =>
    let a := exactMatCoeff i j n
    ((a.1:ℂ)+I*(a.2:ℂ))))
  intro n
  rw [paramSynth_coeff,paramSynth_coeff,Int.natAbs_neg]
  simp only [exactMatCoeff,Int.natAbs_neg]

theorem normalizedMatrix_parameterEven (i j : Fin activeRows) : parameterEven (normalizedMatrix i j) := by
  rw [parameterEven_iff,normalizedMatrix,map_smul,(parameterEven_iff _).mp (roundEntry_parameterEven i j)]

theorem normalizedError_parameterEven (i j : Fin activeRows) : parameterEven (normalizedError i j) := by
  rw [parameterEven_iff,normalizedError,map_smul,parameterError,map_sub,
    (parameterEven_iff _).mp (roundEntry_parameterEven i j),(parameterEven_iff _).mp (exactEntry_parameterEven i j)]

theorem headMulVec_parameterEven (M : Matrix (Fin activeRows) (Fin activeRows) Parameters)
    (C : ℝ) (hC : ∀ j, ∑ i, ‖M i j‖ ≤ C) (z : Head)
    (hM : ∀ i j, parameterEven (M i j)) (hz : ∀ j, parameterEven (z j)) (i : Fin activeRows) :
    parameterEven (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec M C hC z i) := by
  change parameterEven (M.mulVec z.ofLp i)
  rw [parameterEven_iff,Matrix.mulVec,dotProduct,map_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [map_mul,(parameterEven_iff _).mp (hM i j),(parameterEven_iff _).mp (hz j)])

theorem mem_iff_marks (x : Ambient) :
    x ∈ stateSubmodule ↔
      (∀ j : Fin 10, familyParamEven (x j)) ∧
      (∀ (j : Fin 10) k n, j≠9 →
        toRealSeq (x j) (-k,n) = reflectionSign j * toRealSeq (x j) (k,n)) ∧
      (∀ (j : Fin 10) k n, ¬allowedMode j k → toRealSeq (x j) (k,n)=0) := by
  simp only [stateSubmodule,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨⟨hp,ht⟩,hm⟩
    refine ⟨?_,?_,?_⟩
    · intro j k n
      have h := hp j (k,n)
      exact sub_eq_zero.mp h
    · intro j k n hj
      have h := ht j (k,n)
      unfold timeReflectionDefect at h
      rw [ite_eq_right hj] at h
      exact sub_eq_zero.mp h
    · intro j k n hk
      have h := hm j (k,n)
      unfold supportDefect at h
      rwa [ite_eq_right hk] at h
  · rintro ⟨hp,ht,hm⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro j ⟨k,n⟩
      exact sub_eq_zero.mpr (hp j k n)
    · rintro j ⟨k,n⟩
      unfold timeReflectionDefect
      split_ifs with hj
      · rfl
      · exact sub_eq_zero.mpr (ht j k n hj)
    · rintro j ⟨k,n⟩
      unfold supportDefect
      split_ifs with hk
      · rfl
      · exact hm j k n hk

private theorem layoutMarks : ∀ i : Fin activeRows,
    let (j,k) := headRow i
    allowedMode j k ∧ (j≠9 → k≠0 → mirrored j=true) ∧ (k=0 → sineLane j=false) := by native_decide

private theorem allowed_neg (j : Fin 10) (k : ℤ) :
    allowedMode j (-k) ↔ allowedMode j k := by
  unfold allowedMode
  split_ifs <;> omega

private theorem synthPhase_opposite (j : Fin 10) {k : ℤ} (hk : k≠0) :
    insertionPhase j (-k) = reflectionSign j * insertionPhase j k := by
  by_cases h : j=4∨j=6∨j=8
  · by_cases hp : k<0
    · have hn : ¬0<k := by omega
      simp [insertionPhase,analysisPhase,sineLane,h,hp,hn,reflectionSign]
    · have hn : 0<k := by omega
      simp [insertionPhase,analysisPhase,sineLane,h,hp,hn,reflectionSign]
  · simp [insertionPhase,analysisPhase,sineLane,h,reflectionSign]

private theorem laneInsert_coeff (j : Fin 10) (k : ℤ) (f : Parameters) (p : ℤ×ℤ) :
    toRealSeq (laneInsert j k f) p =
      insertionPhase j k * (if p.1=k then toRealSeq f p.2 else 0) +
      (if doubleLane j k then insertionPhase j (-k) *
        (if p.1= -k then toRealSeq f p.2 else 0) else 0) := by
  by_cases h : doubleLane j k=true
  · simp only [laneInsert,h,ite_true,add_apply,smul_apply,toRealSeq_add,Pi.add_apply,
      toRealSeq_smul,Pi.smul_apply,smul_eq_mul,timeInsert_coeff]
  · simp only [laneInsert,h,Bool.false_eq_true,ite_false,add_zero,smul_apply,toRealSeq_smul,Pi.smul_apply,
      smul_eq_mul,timeInsert_coeff]

private theorem lane_marks (i : Fin activeRows) (f : Parameters) (hf : parameterEven f) :
    let (j,k) := headRow i
    familyParamEven (laneInsert j k f) ∧
    (j≠9 → ∀ l n, toRealSeq (laneInsert j k f) (-l,n) =
      reflectionSign j*toRealSeq (laneInsert j k f) (l,n)) ∧
    (∀ l n, ¬allowedMode j l → toRealSeq (laneInsert j k f) (l,n)=0) := by
  have hl := layoutMarks i
  rcases hr : headRow i with ⟨j,k⟩
  rw [hr] at hl
  refine ⟨?_,?_,?_⟩
  · intro l n
    simp only [laneInsert_coeff,hf n]
  · intro hj l n
    simp only [laneInsert_coeff]
    by_cases hk : k=0
    · have hx := hl.2.2 hk
      have hn : ¬(j=4∨j=6∨j=8) := by simpa only [sineLane,decide_eq_false_iff_not] using hx
      have hs : reflectionSign j=1 := by simp [reflectionSign,hn]
      simp [hk,hs,doubleLane]
    · have hm := hl.2.1 hj hk
      have hb : doubleLane j k=true := by simp [doubleLane,hm,hk]
      have h₁ : -l=k ↔ l= -k := by omega
      have h₂ : -l= -k ↔ l=k := by omega
      simp only [h₁,h₂,hb,ite_true]
      have hs := synthPhase_opposite j hk
      have hr' : reflectionSign j^2=1 := by unfold reflectionSign; split_ifs <;> norm_num
      rw [hs]
      linear_combination
        -(insertionPhase j k * (if l= -k then toRealSeq f n else 0))*hr'
  · intro l n h
    have h₁ : l≠k := fun h' => h (h' ▸ hl.1)
    have h₂ : l≠ -k := fun h' => h (h' ▸ (allowed_neg j k).mpr hl.1)
    simp [laneInsert_coeff,h₁,h₂]

theorem expandColumn_mem (i : Fin activeRows) (f : Parameters) (hf : parameterEven f) :
    expandCol i f ∈ stateSubmodule := by
  rw [mem_iff_marks]
  have hh := lane_marks i f hf
  rcases hr : headRow i with ⟨j,k⟩
  rw [hr] at hh
  have hExpand : ∀ q : Fin 10, expandCol i f q =
    if q=j then (((realHeadWeight i)⁻¹:ℝ):ℂ) • laneInsert j k f else 0 := by
    intro q
    unfold expandCol
    simp [hr,PiLp.single_apply,eq_comm]
  refine ⟨?_,?_,?_⟩
  · intro q l n
    rw [hExpand]
    split_ifs with hq
    · simp only [toRealSeq_smul,Pi.smul_apply,hh.1 l n]
    · rfl
  · intro q l n hq
    rw [hExpand]
    split_ifs with hqj
    · subst q
      simp only [toRealSeq_smul,Pi.smul_apply,smul_eq_mul,hh.2.1 hq]
      ring
    · simp only [toRealSeq_zero,Pi.zero_apply,mul_zero]
  · intro q l n hq
    rw [hExpand]
    split_ifs with hqj
    · subst q
      simp only [toRealSeq_smul,Pi.smul_apply,smul_eq_mul,hh.2.2 l n hq,mul_zero]
    · exact congrFun toRealSeq_zero _

theorem expand_mem (z : Head) (hz : ∀ i : Fin activeRows, parameterEven (z i)) :
    expand z ∈ stateSubmodule := by
  unfold expand
  rw [sum_apply]
  exact Submodule.sum_mem _ (fun i _ => expandColumn_mem i _ (hz i))

theorem source_head_mem (x : Ambient) (hx : ∀ j : Fin 10, familyParamEven (x j)) :
    roundedHead x+returnCorrection x ∈ stateSubmodule := by
  apply Submodule.add_mem
  · exact expand_mem _ (headMulVec_parameterEven normalizedMatrix 29 normalizedMatrix_cols _
      normalizedMatrix_parameterEven (compress_parameterEven x hx))
  · exact expand_mem _ (headMulVec_parameterEven normalizedError (2/10^17) normalizedError_cols _
      normalizedError_parameterEven (compress_parameterEven x hx))

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
