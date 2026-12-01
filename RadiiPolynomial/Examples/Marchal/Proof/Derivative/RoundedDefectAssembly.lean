import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ProjectedAtomLift
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CachedFar

/-! Combine the far mode estimate and the near marked column estimates
on the actual closed-state derivative. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1050000

private theorem directionAtoms_shape (j : Fin 10) (k : ℤ) (a : ℤ×(ℤ×ℤ))
    (ha : a∈directionAtoms j k) : a.1.natAbs=k.natAbs ∧ ‖gaussianValue a.2‖=1 := by
  unfold directionAtoms at ha
  split_ifs at ha
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [gaussianValue,gauss]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [gaussianValue,gauss]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    subst a
    simp [gaussianValue,gauss]

private theorem norm_sum_list_le_count {U : Type*} [NormedAddCommGroup U] {ι : Type*}
    (f : ι→U) (l : List ι) (c : ℝ) (h : ∀ i∈l, ‖f i‖ ≤ c) :
    ‖(l.map f).sum‖ ≤ (l.length:ℝ)*c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans ((add_le_add (h i (by simp))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).trans_eq (add_comm _ _))

private theorem norm_direction_from_single (T : Ambient→L[ℂ] Ambient)
    (j : Fin 10) (k n : ℤ) (C : ℝ)
    (h : ∀ m : ℤ, m.natAbs=k.natAbs →
      ‖T (injectL j (single (m,n) (1:ℂ)))‖≤C*timeWeight k) :
    ‖T (columnDirection j k n)‖≤C*(((directionAtoms j k).length:ℝ)*timeWeight k) := by
  unfold columnDirection timeDirection
  let L : Family →L[ℂ] Ambient := T.comp (injectL j)
  change ‖L (((directionAtoms j k).map (fun (m,a) => single (m,n) (gaussianValue a))).sum)‖≤_
  rw [map_list_sum,List.map_map]
  have h' (a : ℤ×(ℤ×ℤ)) (ha : a∈directionAtoms j k) :
      ‖L (single (a.1,n) (gaussianValue a.2))‖≤C*timeWeight k := by
    have hShape := directionAtoms_shape j k a ha
    rw [single_smul,map_smul,norm_smul,hShape.2,one_mul]
    exact h a.1 hShape.1
  apply le_trans
    (norm_sum_list_le_count (fun a : ℤ×(ℤ×ℤ) => L (single (a.1,n) (gaussianValue a.2)))
      (directionAtoms j k) (C*timeWeight k) h')
  exact le_of_eq (by ring)

theorem norm_far_direction (j : Fin 10) (hj : 3≤j.val) (k n : ℤ) (hk : 140<k.natAbs) :
    ‖roundedDefect (columnDirection j k n)‖≤
      (13/40:ℝ)*(((directionAtoms j k).length:ℝ)*timeWeight k) := by
  apply norm_direction_from_single
  intro m hm
  have hFar : 140<m.natAbs := by rwa [hm]
  have hW : timeWeight m=timeWeight k := by simp [timeWeight,hm]
  rw [←hW]
  exact rounded_far_defect j hj m n hFar (catalogueFarCost_check j hj)

theorem norm_roundedDefect_of_near
    (hNear : ∀ q : Fin nearColumnCount,
      ‖roundedDefect (nearDirection q)‖ ≤ (699/1000:ℝ)*nearWeight q) :
    ‖roundedDefect.comp ambientProjection‖ ≤ 699/1000 := by
  apply norm_by_ambient_atoms _ _ (by norm_num)
  intro j p
  rcases p with ⟨k,n⟩
  apply projection_atom_from_directions _ _ (by norm_num)
  intro i m s hm
  have hrep := representativeAbs i m
  have hw : timeWeight (representativeMode i m)=timeWeight m := by simp [timeWeight,hrep]
  by_cases hb : m.natAbs ≤ 140
  · obtain ⟨q,hq⟩ := near_coverage i m hb hm
    have h := near_bound_all_parameters (699/1000) hNear q s
    simpa [nearWeight,hq,hw] using h
  · have hi : 3 ≤ i.val := by
      by_contra hi
      have hs : m=0 := by simpa [allowedMode,show i.val<3 by omega] using hm.1
      simp [hs] at hb
    have hfar := norm_far_direction i hi (representativeMode i m) s (by omega)
    rw [hw] at hfar
    apply hfar.trans
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (PosWeight.weight_nonneg _))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
