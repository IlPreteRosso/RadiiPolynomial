import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadCoordinateDetection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridNumbers

/-! The real structure of the Fourier–Chebyshev state reflects both
indices and conjugates the scalar coefficient. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped ENNReal BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

private theorem familyNegWeight (p : ℤ×ℤ) :
    prodWeight timeWeight parameterWeight (-p)=prodWeight timeWeight parameterWeight p := by
  rcases p with ⟨k,n⟩
  change timeWeight (-k)*1=timeWeight k*1
  simp [timeWeight]

theorem familyReflWeight (p : ℤ×ℤ) :
    FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) (-p)≤
      FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) p := by
  rw [WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight,
    familyNegWeight]

def familyConj (f : Family) : Family := coeffConj (refl familyReflWeight f)

theorem familyConj_coeff (f : Family) (p : ℤ×ℤ) :
    toRealSeq (familyConj f) p=starRingEnd ℂ (toRealSeq f (-p)) := by
  rw [familyConj,toRealSeq_coeffConj,toRealSeq_refl]

theorem familyConj_norm (f : Family) : ‖familyConj f‖=‖f‖ := by
  unfold familyConj
  rw [LinearIsometryEquiv.norm_map]
  exact le_antisymm (norm_refl_le familyReflWeight f)
    ((congrArg norm (refl_refl familyReflWeight f)).symm.trans_le
      (norm_refl_le familyReflWeight (refl familyReflWeight f)))

theorem familyConj_sub (f g : Family) : familyConj (f-g)=familyConj f-familyConj g := by
  simp only [familyConj,map_sub]

theorem familyConj_mul (f g : Family) : familyConj (f*g)=familyConj f*familyConj g := by
  change coeffConjRingHom (refl familyReflWeight (f*g)) =
    coeffConjRingHom (refl familyReflWeight f)*coeffConjRingHom (refl familyReflWeight g)
  simp only [map_mul]

theorem familyConj_preserves_state (x : Ambient) (hx : x∈stateSubmodule) :
    WithLp.toLp 1 (fun j => familyConj (x j)) ∈ stateSubmodule := by
  rcases (mem_iff_marks _).mp hx with ⟨hP,hT,hS⟩
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro j k n
    change toRealSeq (familyConj (x j)) (k,-n)=toRealSeq (familyConj (x j)) (k,n)
    rw [familyConj_coeff,familyConj_coeff]
    rw [show -(k,-n)=(-k,n) by exact Prod.ext rfl (neg_neg _)]
    change starRingEnd ℂ (toRealSeq (x j) (-k,n))=
      starRingEnd ℂ (toRealSeq (x j) (-k,-n))
    rw [hP j (-k) n]
  · intro j k n hj
    change toRealSeq (familyConj (x j)) (-k,n)=
      reflectionSign j*toRealSeq (familyConj (x j)) (k,n)
    rw [familyConj_coeff,familyConj_coeff]
    change starRingEnd ℂ (toRealSeq (x j) (-(-k),-n))=
      reflectionSign j*starRingEnd ℂ (toRealSeq (x j) (-k,-n))
    rw [hT j (-k) (-n) hj,map_mul]
    have h : starRingEnd ℂ (reflectionSign j)=reflectionSign j := by
      unfold reflectionSign
      split_ifs <;> simp
    rw [h]
  · intro j k n hk
    change toRealSeq (familyConj (x j)) (k,n)=0
    rw [familyConj_coeff]
    have hNeg : ¬allowedMode j (-k) := by
      unfold allowedMode at hk ⊢
      split_ifs at hk ⊢ <;> omega
    change starRingEnd ℂ (toRealSeq (x j) (-k,-n))=0
    rw [hS j (-k) (-n) hNeg,map_zero]

def conjState (x : ClosedState) : ClosedState :=
  ⟨WithLp.toLp 1 (fun j => familyConj (x.val j)),familyConj_preserves_state _ x.property⟩

theorem norm_conjState_sub (x c : ClosedState) : ‖conjState x-conjState c‖=‖x-c‖ := by
  change ‖(conjState x).val-(conjState c).val‖=‖x.val-c.val‖
  rw [sumNorm,sumNorm (x.val-c.val)]
  apply Finset.sum_congr rfl
  intro j _
  change ‖familyConj (x.val j)-familyConj (c.val j)‖=‖x.val j-c.val j‖
  rw [←familyConj_sub,familyConj_norm]

theorem center_conjugate_coeff (j : Fin 10) (k n : ℤ)
    (hk : k.natAbs≤70) (hn : n.natAbs≤20) :
    center j.val (-k) n = ((center j.val k n).1,-(center j.val k n).2) := by
  let p : Fin 141 := ⟨(k+70).toNat,by omega⟩
  let q : Fin 41 := ⟨(n+20).toNat,by omega⟩
  have hp : (p.val:ℤ)-70=k := by dsimp [p]; omega
  have hq : (q.val:ℤ)-20=n := by dsimp [q]; omega
  have h := center_conjugate_check j p q
  simpa only [markedCenterConjugate,hp,hq] using h

theorem conjState_center : conjState regeneratedCenter=regeneratedCenter := by
  apply Subtype.ext
  ext j
  change familyConj (regenerated j)=regenerated j
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n⟩
  rw [familyConj_coeff]
  change starRingEnd ℂ (toRealSeq (regenerated j) (-k,-n))=toRealSeq (regenerated j) (k,n)
  have he := ((mem_iff_marks _).mp regeneratedCenter.property).1 j (-k) n
  change toRealSeq (regenerated j) (-k,-n)=toRealSeq (regenerated j) (-k,n) at he
  rw [he,regenerated_coeff,regenerated_coeff]
  have hBox : indexed 70 20 (-k,n)↔indexed 70 20 (k,n) := by
    unfold indexed
    dsimp
    omega
  rw [if_congr hBox rfl rfl]
  split_ifs with happ
  · have ha := (indexed_iff_abs _ _ _).mp happ
    rw [nominal,nominal,center_conjugate_coeff j k n ha.1 ha.2]
    simp [gauss,map_mul]
  · simp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
