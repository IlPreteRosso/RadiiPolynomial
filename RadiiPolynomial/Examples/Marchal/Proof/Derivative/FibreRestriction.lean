import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FullDefectCertificate

/-! Contractivity and uniqueness descend to a parameter fibre using
the norm-one constant insertion on the marked spatial subspace. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def insertFibre (y : Fibre) : Ambient := WithLp.toLp 1 (fun j => insertConstant (y j))

theorem norm_fibrePoint_le (θ : ℝ) (x : Ambient) : ‖fibrePoint θ x‖ ≤ ‖x‖ := by
  rw [sumNorm,sumNorm]
  apply Finset.sum_le_sum
  intro j _
  change ‖partialEval θ (x j)‖≤‖x j‖
  simpa only [one_mul] using (partialEval θ).le_of_opNorm_le (norm_partialEval_le θ) (x j)

theorem norm_insertFibre (y : Fibre) : ‖insertFibre y‖=‖y‖ := by
  rw [sumNorm,sumNorm]
  exact Finset.sum_congr rfl (fun j _ => norm_insertConstant (y j))

theorem fibrePoint_sub (θ : ℝ) (x y : Ambient) :
    fibrePoint θ (x-y)=fibrePoint θ x-fibrePoint θ y := by
  ext j
  exact map_sub (partialEval θ) (x j) (y j)

theorem fibrePoint_add (θ : ℝ) (x y : Ambient) :
    fibrePoint θ (x+y)=fibrePoint θ x+fibrePoint θ y := by
  ext j
  exact map_add (partialEval θ) (x j) (y j)

theorem insertFibre_sub (x y : Fibre) :
    insertFibre (x-y)=insertFibre x-insertFibre y := by
  ext j
  exact map_sub insertConstant (x j) (y j)

theorem fibrePoint_insert (θ : ℝ) (y : Fibre) : fibrePoint θ (insertFibre y)=y := by
  ext j
  exact DFunLike.congr_fun (partialEval_insertConstant θ) (y j)

def hasFibreMarks (y : Fibre) : Prop :=
  (∀ (j : Fin 10) (k : ℤ), j≠9 →
    toRealSeq (y j) (-k)=reflectionSign j*toRealSeq (y j) k) ∧
  (∀ (j : Fin 10) (k : ℤ), ¬allowedMode j k → toRealSeq (y j) k=0)

theorem hasFibreMarks_sub {x y : Fibre} (hx : hasFibreMarks x) (hy : hasFibreMarks y) :
    hasFibreMarks (x-y) := by
  constructor
  · intro j k hj
    change toRealSeq (x j-y j) (-k)=reflectionSign j*toRealSeq (x j-y j) k
    simp only [toRealSeq_sub,Pi.sub_apply,hx.1 j k hj,hy.1 j k hj,mul_sub]
  · intro j k hk
    change toRealSeq (x j-y j) k=0
    simp only [toRealSeq_sub,Pi.sub_apply,hx.2 j k hk,hy.2 j k hk,sub_self]

theorem fibrePoint_marks (θ : ℝ) (x : ClosedState) : hasFibreMarks (fibrePoint θ x.val) := by
  have h := (mem_iff_marks _).mp x.property
  constructor
  · intro j k hj
    change toRealSeq (partialEval θ (x.val j)) (-k)=reflectionSign j*
      toRealSeq (partialEval θ (x.val j)) k
    rw [partialEval_coefficient,partialEval_coefficient]
    have hs : selectTime (-k) (x.val j)=reflectionSign j • selectTime k (x.val j) := by
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_smul,Pi.smul_apply,selectTime_coeff]
      exact h.2.1 j k n hj
    rw [hs,map_smul,smul_eq_mul]
  · intro j k hk
    change toRealSeq (partialEval θ (x.val j)) k=0
    rw [partialEval_coefficient]
    have hs : selectTime k (x.val j)=0 := by
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply]
      exact h.2.2 j k n hk
    rw [hs,map_zero]

theorem insertFibre_marks (y : Fibre) (h : hasFibreMarks y) : insertFibre y∈stateSubmodule := by
  apply (mem_iff_marks _).mpr
  have hC (j : Fin 10) (k n : ℤ) :
      toRealSeq (insertFibre y j) (k,n)=if n=0 then toRealSeq (y j) k else 0 :=
    toRealSeq_embFst timeWeight parameterWeight (y j) k n
  refine ⟨?_,?_,?_⟩
  · intro j k n
    rw [hC,hC]
    by_cases hn : n=0 <;> simp [hn]
  · intro j k n hj
    rw [hC,hC]
    by_cases hn : n=0 <;> simp [hn,h.1 j k hj]
  · intro j k n hk
    rw [hC,h.2 j k hk]
    simp

def centredLift (θ : ℝ) (y : Fibre) (hy : hasFibreMarks y) : ClosedState :=
  ⟨regeneratedCenter.val+insertFibre (y-fibrePoint θ regeneratedCenter.val),
    stateSubmodule.add_mem regeneratedCenter.property
      (insertFibre_marks _ (hasFibreMarks_sub hy (fibrePoint_marks θ regeneratedCenter)))⟩

theorem fibrePoint_centredLift (θ : ℝ) (y : Fibre) (hy : hasFibreMarks y) :
    fibrePoint θ (centredLift θ y hy).val=y := by
  unfold centredLift
  simp only [fibrePoint_add,fibrePoint_insert]
  abel

theorem norm_centredLift_error (θ : ℝ) (y : Fibre) (hy : hasFibreMarks y) :
    ‖centredLift θ y hy-regeneratedCenter‖=‖y-fibrePoint θ regeneratedCenter.val‖ := by
  change ‖regeneratedCenter.val+insertFibre (y-fibrePoint θ regeneratedCenter.val)-
    regeneratedCenter.val‖ = _
  rw [add_comm regeneratedCenter.val,add_sub_cancel_right,norm_insertFibre]

theorem norm_centredLift_sub (θ : ℝ) (y z : Fibre) (hy : hasFibreMarks y) (hz : hasFibreMarks z) :
    ‖centredLift θ y hy-centredLift θ z hz‖=‖y-z‖ := by
  change ‖(regeneratedCenter.val+insertFibre (y-fibrePoint θ regeneratedCenter.val))-
    (regeneratedCenter.val+insertFibre (z-fibrePoint θ regeneratedCenter.val))‖ = _
  rw [add_sub_add_left_eq_sub,←insertFibre_sub,sub_sub_sub_cancel_right,norm_insertFibre]

def stepNewton (x : ClosedState) : ClosedState := x-validatedStep x

theorem stepNewton_lip (x y : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hy : y∈ball regeneratedCenter (1/10^6)) :
    ‖stepNewton x-stepNewton y‖ ≤ (161/200:ℝ)*‖x-y‖ := by
  let c := regeneratedCenter
  let r : ℝ := 1/10^6
  let T : ClosedState→ClosedState := fun x => x-validatedStep x
  let DT : ClosedState→(ClosedState→L[ℝ] ClosedState) :=
    fun x => ContinuousLinearMap.id ℝ ClosedState-closedRealDerivative x
  have hB (x : ClosedState) (hx : x∈ball c r) : ‖DT x‖ ≤ 161/200 := by
    have hd : ‖x-c‖≤r := by
      simpa only [mem_closedBall,dist_eq_norm] using ball_subset_closedBall hx
    have hc : ‖c-regeneratedCenter‖≤(1/10^6:ℝ) := by
      rw [show c=regeneratedCenter from rfl,sub_self,norm_zero]
      norm_num
    have hVar := closedRealCurvature x c hd hc
    have hDef : ‖DT c‖≤7/10 := by
      unfold DT c
      rw [realDefect_eq]
      exact actual_centre_defect
    have he : DT x=DT c-(closedRealDerivative x-closedRealDerivative c) := by
      dsimp [DT]
      abel
    rw [he]
    refine (norm_sub_le (DT c) (closedRealDerivative x-closedRealDerivative c)).trans ?_
    refine (add_le_add hDef hVar).trans ?_
    change ‖x-c‖≤(1/10^6:ℝ) at hd
    linarith
  have hDT (x : ClosedState) (_hx : x∈ball c r) :
      HasFDerivWithinAt T (DT x) (ball c r) x :=
    (hasFDerivWithinAt_id x _).sub (closed_real_hasFDerivAt x).hasFDerivWithinAt
  exact (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le hDT hB hy hx

theorem fibre_point_contraction (θ : ℝ) (y z : Fibre)
    (hy : hasFibreMarks y) (hz : hasFibreMarks z)
    (hY : ‖y-fibrePoint θ regeneratedCenter.val‖ < 1/10^6)
    (hZ : ‖z-fibrePoint θ regeneratedCenter.val‖ < 1/10^6)
    (hy0 : fibrePoint θ (validatedStep (centredLift θ y hy)).val=0)
    (hz0 : fibrePoint θ (validatedStep (centredLift θ z hz)).val=0) :
    y=z := by
  let c := regeneratedCenter
  let r : ℝ := 1/10^6
  let Y := centredLift θ y hy
  let Z := centredLift θ z hz
  have hBY : Y∈ball c r := by simpa only [mem_ball,dist_eq_norm,Y,c,r,norm_centredLift_error] using hY
  have hBZ : Z∈ball c r := by simpa only [mem_ball,dist_eq_norm,Z,c,r,norm_centredLift_error] using hZ
  have hLip := stepNewton_lip Y Z hBY hBZ
  have hEQ : fibrePoint θ ((stepNewton Y-stepNewton Z):ClosedState).val=y-z := by
    change fibrePoint θ ((Y.val-(validatedStep Y).val)-(Z.val-(validatedStep Z).val))=_
    dsimp only [Y,Z]
    rw [fibrePoint_sub,fibrePoint_sub,fibrePoint_sub,fibrePoint_centredLift,
      fibrePoint_centredLift,hy0,hz0,sub_zero,sub_zero]
  have hCon := norm_fibrePoint_le θ ((stepNewton Y-stepNewton Z):ClosedState).val
  rw [hEQ] at hCon
  change ‖y-z‖≤‖stepNewton Y-stepNewton Z‖ at hCon
  have h9 : ‖y-z‖≤(161/200:ℝ)*‖y-z‖ :=
    hCon.trans (by simpa only [Y,Z,norm_centredLift_sub] using hLip)
  have h0 : ‖y-z‖=0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
