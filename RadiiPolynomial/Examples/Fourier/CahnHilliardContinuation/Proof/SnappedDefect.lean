import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnappedForcing
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.EquationSymmetry

/-! Relate the finite signed computations to the actual derivative. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def tailLinear : Family →L[ℂ] Family :=
  preconditionedLinear - regeneratedInverse.comp (boundedLaplacian (Real.pi^2))

private theorem tailLinear_column (j : ℕ) :
    tailLinear (evenSpatialAtom j) = if j≤20 then 0 else evenSpatialAtom j := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [tailLinear,tailLinear_coeff,evenSpatialAtom_coeff]
  by_cases hj : j≤20
  · rw [ite_eq_left hj,toRealSeq_zero,Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hj,evenSpatialAtom_coeff]
    split_ifs <;> first | rfl | omega

private theorem boundedLap_even_tail (j : ℕ) (hj : 20<j) :
    boundedLaplacian piSquareQ (evenSpatialAtom j)=0 := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [boundedLaplacian_coeff,evenSpatialAtom_coeff,toRealSeq_zero,Pi.zero_apply]
  by_cases hk : k.natAbs≤20
  · rw [ite_eq_left hk,ite_eq_right (by omega : ¬(k.natAbs=j ∧ n=0 ∧ m=0)),mul_zero]
  · simp only [ite_eq_right hk,mul_zero,zero_mul]

theorem snappedDefect_response (j : ℕ) :
    (ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j) =
      snappedDiagDefect j - snappedInverse (multiplierResponse j) := by
  change (ContinuousLinearMap.id ℂ Family -
    (tailLinear + snappedInverse.comp (boundedLaplacian piSquareQ) +
      snappedInverse.comp (mulLeftCLM (multiplier snapApproximation)))) (evenSpatialAtom j) = _
  simp only [sub_apply,ContinuousLinearMap.id_apply,add_apply,ContinuousLinearMap.comp_apply,
    mulLeftCLM_apply, multiplierResponse,tailLinear_column,snappedDiagDefect]
  by_cases hj : j≤20
  · simp only [ite_eq_left hj,zero_add]
    abel
  · simp only [ite_eq_right hj,boundedLap_even_tail _ (lt_of_not_ge hj),map_zero,add_zero]
    abel

theorem coarse_actual_columns (j : ℕ) (hj : j≤60) (h : j∉exceptions) :
    ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom j)‖ ≤ 0.3*columnWeight j := by
  rw [snappedDefect_response]
  have hgate := signedCoarseDefect_gate ⟨j,by omega⟩ h
  have hgateCast : (signedCoarseDefect j:ℝ) ≤ ((3/10:ℚ):ℝ) := Rat.cast_le.mpr hgate
  have hgate' : (signedCoarseDefect j:ℝ) ≤ 0.3 := by
    simpa only [show ((3/10:ℚ):ℝ) = 0.3 by norm_num] using hgateCast
  have hm : (spatialMultiplicity j:ℝ)=columnWeight j := multiplicity_real j
  have hpos : (0:ℝ) < spatialMultiplicity j := by
    rw [hm,columnWeight]
    split_ifs <;> norm_num
  calc
    _ ≤ (spatialMultiplicity j:ℝ)*(signedDiagMass j:ℝ)+(signedForcingMass j:ℝ) :=
      (norm_sub_le _ _).trans (add_le_add (snappedDiagDefect_bound j) (snappedForcing_bound j))
    _ = (spatialMultiplicity j:ℝ)*(signedCoarseDefect j:ℝ) := by
      rw [signedCoarseDefect,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,mul_add]
      field_simp
    _ ≤ (spatialMultiplicity j:ℝ)*0.3 := mul_le_mul_of_nonneg_left hgate' hpos.le
    _ = 0.3*columnWeight j := by rw [hm,mul_comm]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
