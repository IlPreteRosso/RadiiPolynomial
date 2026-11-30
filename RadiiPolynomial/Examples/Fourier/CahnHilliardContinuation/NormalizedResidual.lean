import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.RegeneratedMap

/-! Exact factorization of the actual preconditioned cubic map through the
bounded row-normalized equations. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def zeroSpatialSymbol (j : Grid) : ℂ := if j.1 = 0 then 1 else 0

private theorem zeroSpatialSymbol_bound (j : Grid) : ‖zeroSpatialSymbol j‖ ≤ 1 := by
  unfold zeroSpatialSymbol
  split_ifs <;> simp

private def zeroSpatial : Family →L[ℂ] Family :=
  diagCLM zeroSpatialSymbol 1 zeroSpatialSymbol_bound

private theorem zeroSpatial_atom (j : Grid) :
    zeroSpatial (familyAtom j) = zeroSpatialSymbol j • familyAtom j := by
  rw [zeroSpatial, diagCLM_single, mul_one, single_smul]

private theorem drop_atom (j : Grid) :
    familyDropConstant (familyAtom j) = dropConstant j.1 • familyAtom j := by
  rw [familyDropConstant, diagCLM_single, Function.comp_apply, mul_one, single_smul]

private theorem rescale_atom (j : Grid) :
    familyLapRescale (familyAtom j) = lapRescale j.1 • familyAtom j := by
  rw [familyLapRescale, diagCLM_single, Function.comp_apply, mul_one, single_smul]

def normalizedPreconditioner : Family →L[ℂ] Family :=
  preconditionedLinear + regeneratedInverse.comp zeroSpatial

private theorem normalizedPreconditioner_zeroMode (j : Grid) (hj : j.1 = 0) :
    normalizedPreconditioner (familyAtom j) = regeneratedInverse (familyAtom j) := by
  have h : j.1.natAbs ≤ 20 := by simp [hj]
  simp [normalizedPreconditioner, zeroSpatial_atom, zeroSpatialSymbol, hj, lap_zero,
    preconditionedLinear_head j h]

private theorem normalizedPreconditioner_nonzeroMode (j : Grid) (hj : j.1 ≠ 0) :
    normalizedPreconditioner (familyAtom j) = preconditionedLinear (familyAtom j) := by
  simp [normalizedPreconditioner, zeroSpatial_atom, zeroSpatialSymbol, hj]

private theorem normalized_drop :
    normalizedPreconditioner.comp familyDropConstant = preconditionedLinear := by
  apply continuousLinearMap_ext
  intro j
  by_cases hj : j.1 = 0
  · have h : j.1.natAbs ≤ 20 := by simp [hj]
    simp [ContinuousLinearMap.comp_apply, drop_atom, dropConstant, hj,
      preconditionedLinear_head j h, lap_zero]
  · simp [ContinuousLinearMap.comp_apply, drop_atom, dropConstant, hj,
      normalizedPreconditioner_nonzeroMode j hj]

private theorem inverse_high (j : Grid) (hj : 20 < j.1.natAbs) :
    regeneratedInverse (familyAtom j) = lapRescale j.1 • familyAtom j := by
  rw [regeneratedInverse_eq_tail]
  · rw [inverseLaplacianTail, diagCLM_single, ite_eq_left hj, mul_one, single_smul]
  · intro n hn
    rw [toRealSeq_single, ite_eq_right]
    intro h
    subst n
    omega

private theorem normalized_rescale :
    normalizedPreconditioner.comp familyLapRescale = regeneratedInverse := by
  apply continuousLinearMap_ext
  intro j
  simp only [ContinuousLinearMap.comp_apply, rescale_atom, map_smul]
  by_cases hj : j.1 = 0
  · simp [lapRescale, hj, normalizedPreconditioner_zeroMode j hj]
  · rw [normalizedPreconditioner_nonzeroMode j hj]
    by_cases h : j.1.natAbs ≤ 20
    · have hL : lap j.1 ≠ 0 := by simp [lap, hj, Real.pi_ne_zero]
      rw [preconditionedLinear_head j h, lapRescale, ite_eq_right hj, smul_smul,
        inv_mul_cancel₀ hL, one_smul]
    · have hh : 20 < j.1.natAbs := by omega
      rw [preconditionedLinear_high j hh, inverse_high j hh]

theorem preconditionedG_factor (u : Family) :
    preconditionedG u = normalizedPreconditioner (chartResidual u) := by
  rw [chartResidual, map_add]
  change preconditionedG u = (normalizedPreconditioner.comp familyDropConstant) u +
    (normalizedPreconditioner.comp familyLapRescale) _
  rw [normalized_drop, normalized_rescale]
  rfl

theorem steady_of_preconditioned_zero
    (h : Set.InjOn normalizedPreconditioner {w | CosineFamily w})
    (u : Family) (hs : CosineFamily (chartResidual u)) (hu : preconditionedG u = 0) :
    FamilySteadyMode u := by
  apply (chart_residual_iff _).mp
  have hz : (0 : Family) ∈ {w | CosineFamily w} := by
    change CosineFamily (0 : Family)
    constructor <;> simp [toRealSeq_zero]
  refine h hs hz ?_
  rw [← preconditionedG_factor, hu, map_zero]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
