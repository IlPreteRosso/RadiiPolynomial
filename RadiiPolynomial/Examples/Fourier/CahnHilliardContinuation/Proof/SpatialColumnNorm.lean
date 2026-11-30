import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FoldedRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PhysicalWithY

/-! Exact column norm reduction on the real cosine state.
Parameter translation is isometric, and the spatial reflection projector
converts the positive-frequency columns into normalized signed atoms. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def spatialFlip (n : Grid) : Grid := (-n.1,n.2)
private theorem spatialFlip_twice (n : Grid) : spatialFlip (spatialFlip n) = n := by
  simp [spatialFlip]

def spatialReflection : Family →L[ℂ] Family :=
  liftCLM (fun n => familyAtom (spatialFlip n)) 1 (fun n => by
    rw [norm_familyAtom,WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one])

private theorem reflect_atom (n : Grid) :
    spatialReflection (familyAtom n) = familyAtom (spatialFlip n) := by
  simp [spatialReflection]

private theorem reflectedCoefficients (x : Family) (n : Grid) :
    toRealSeq (spatialReflection x) n = toRealSeq x (spatialFlip n) := by
  let obs : Family →L[ℂ] ℂ := coeffCLM n
  have h := (hasSum_single_mapCLM spatialReflection x).mapL obs
  change obs (spatialReflection x) = _
  rw [← h.tsum_eq, tsum_eq_single (spatialFlip n)]
  · rw [single_smul,map_smul,reflect_atom,spatialFlip_twice,map_smul,coeffCLM_apply,
      toRealSeq_single,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro i hi
    have he : n ≠ spatialFlip i := by
      intro hh
      apply hi
      rw [hh,spatialFlip_twice]
    rw [single_smul,map_smul,reflect_atom,map_smul,coeffCLM_apply,
      toRealSeq_single,ite_eq_right he,smul_zero]

def spatialEven : Family →L[ℂ] Family :=
  (1/2 : ℂ) • (ContinuousLinearMap.id ℂ Family + spatialReflection)

private theorem spatialEven_fixes {x : Family} (h : CosineFamily x) :
    spatialEven x = x := by
  apply ext_toRealSeq
  funext n
  rw [spatialEven, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    toRealSeq_smul, Pi.smul_apply,toRealSeq_add,Pi.add_apply,reflectedCoefficients,spatialFlip,h.spatial]
  simp only [smul_eq_mul]
  ring

private theorem shiftedAtom (n : Grid) :
    spatialEven (familyAtom n) =
      (if n.1=0 then 1 else 1/2:ℂ) • parameterShift n.2 (evenSpatialAtom n.1.natAbs) := by
  rcases n with ⟨k,p,q⟩
  rw [spatialEven, smul_apply, add_apply, ContinuousLinearMap.id_apply, reflect_atom]
  by_cases hk : k=0
  · subst k
    simp [spatialFlip,parameterShift,evenSpatialAtom]
    module
  · have hn : (k, p, q).1.natAbs ≠ 0 := by simpa using hk
    rw [ite_eq_right (show (k,p,q).1 ≠ 0 from hk),evenSpatialAtom,ite_eq_right hn]
    simp only [spatialFlip,parameterShift,mulRightCLM_apply,add_mul,single_mul_single,
      mul_one,Prod.mk_add_mk,zero_add,add_zero]
    obtain hh | hh := Int.natAbs_eq k
    · rw [← hh]
    · have hz := congrArg Neg.neg hh
      simp only [neg_neg] at hz
      rw [← hz,add_comm,neg_neg]

set_option maxRecDepth 2048 in
theorem norm_of_even_spatial_columns
    (D : Family →L[ℂ] Family) (Z : ℝ)
    (hs : ∀ p v, D (parameterShift p v) = parameterShift p (D v))
    (hc : ∀ j : ℕ, ‖D (evenSpatialAtom j)‖ ≤ Z*(if j=0 then 1 else 2))
    (x : Family) (hx : CosineFamily x) : ‖D x‖ ≤ Z*‖x‖ := by
  have hcol (n : Grid) : ‖(D.comp spatialEven) (familyAtom n)‖ ≤
      Z * FiberTrivialization.weight (E := WeightedScalar ℂ unitWeight) n := by
    rw [WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one,ContinuousLinearMap.comp_apply,
      shiftedAtom,map_smul,hs,norm_smul,paramShift_norm]
    by_cases hz : n.1=0
    · have h0 : n.1.natAbs=0 := by simp [hz]
      rw [ite_eq_left hz,norm_one,one_mul,h0]
      simpa using hc 0
    · have hz' : n.1.natAbs≠0 := by simpa using hz
      rw [ite_eq_right hz,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]]
      have h := hc n.1.natAbs
      rw [ite_eq_right hz'] at h
      linarith
  have h := norm_le_of_cols (D.comp spatialEven) hcol x
  rwa [ContinuousLinearMap.comp_apply,spatialEven_fixes hx] at h

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
