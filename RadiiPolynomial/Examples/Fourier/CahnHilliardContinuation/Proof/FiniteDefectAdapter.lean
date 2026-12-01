import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.DerivativeTransfer
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SpatialColumnNorm

/-! The finite snapped cosine columns are precisely the remaining
quantitative hypotheses for the decoded derivative defect. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def columnWeight (j : ℕ) : ℝ := if j=0 then 1 else 2

private theorem evenSpatialAtom_norm_le (j : ℕ) : ‖evenSpatialAtom j‖ ≤ columnWeight j := by
  by_cases hj : j=0
  · simp [evenSpatialAtom,columnWeight,hj]
  · rw [evenSpatialAtom,ite_eq_right hj,columnWeight,ite_eq_right hj]
    simpa only [norm_familyAtom,one_add_one_eq_two] using
      norm_add_le (familyAtom ((j:ℤ),0,0)) (familyAtom (-(j:ℤ),0,0))

set_option maxRecDepth 2048 in
private theorem original_defect_cosineColumns
    (hZ : ∀ j ≤ 60, ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j)‖ ≤
      0.3*columnWeight j) :
    ∀ j : ℕ, ‖(ContinuousLinearMap.id ℂ Family - preconditionedDG approximation) (evenSpatialAtom j)‖ ≤
      derivativeDefectBound*columnWeight j := by
  intro j
  by_cases hj : j≤60
  · have he : (ContinuousLinearMap.id ℂ Family - preconditionedDG approximation) (evenSpatialAtom j) =
      (ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j) -
        (preconditionedDG approximation-snappedDG) (evenSpatialAtom j) := by
      simp only [sub_apply]
      abel
    have hh : ‖(preconditionedDG approximation-snappedDG) (evenSpatialAtom j)‖ ≤
      (4/10^8 : ℝ)*columnWeight j :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul derivativeSnap_error (evenSpatialAtom_norm_le j) (norm_nonneg _) (by norm_num))
    rw [he]
    calc
      _ ≤ 0.3*columnWeight j + (4/10^8 : ℝ)*columnWeight j :=
        (norm_sub_le _ _).trans (add_le_add (hZ j hj) hh)
      _ ≤ derivativeDefectBound*columnWeight j := by
        have hw : 0 ≤ columnWeight j := by unfold columnWeight; split_ifs <;> norm_num
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num [derivativeDefectBound]) hw
  · have hj' : 60 < j := lt_of_not_ge hj
    have h0 : j≠0 := by omega
    have hh₁ : 60 < (((j:ℤ),0,0):Grid).1.natAbs := by simpa using hj'
    have hh₂ : 60 < ((-(j:ℤ),0,0):Grid).1.natAbs := by simpa using hj'
    rw [evenSpatialAtom,ite_eq_right h0,map_add,columnWeight,ite_eq_right h0]
    have hu := (norm_add_le _ _).trans
      (add_le_add (regenerated_tail_budget _ hh₁) (regenerated_tail_budget _ hh₂))
    exact hu.trans (by norm_num [derivativeDefectBound])

set_option maxRecDepth 2048 in
theorem decodedDefect_of_snappedFinite
    (hdg : ∀ u v : CosineCoefficients, preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace)
    (hZ : ∀ j ≤ 60, ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j)‖ ≤
      0.3*columnWeight j) :
    ‖ContinuousLinearMap.id ℝ CosineCoefficients - restrictDG hdg cosineCenter‖ ≤
      derivativeDefectBound := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num [derivativeDefectBound])
  intro v
  let D := ContinuousLinearMap.id ℂ Family - preconditionedDG approximation
  change ‖D (v:Family)‖ ≤ derivativeDefectBound * ‖(v:Family)‖
  have hShift (p : ℤ×ℤ) (x : Family) : D (parameterShift p x) = parameterShift p (D x) := by
    simp only [D,sub_apply,ContinuousLinearMap.id_apply,preconditionedDG_parameterShift,map_sub]
  exact norm_of_even_spatial_columns D derivativeDefectBound hShift
    (original_defect_cosineColumns hZ) (v:Family) (cosine_state v)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
