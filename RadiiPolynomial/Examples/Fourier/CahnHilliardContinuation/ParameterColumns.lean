import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.RegeneratedMap

/-! Parameter translation leaves the signed unit-weight column norms
unchanged. The approximate inverse's entries are coefficient multipliers
in the two parameter directions. -/

noncomputable section
open RadiiPolynomial RadiiPolynomial.lpOneAlg

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

def parameterShift (p : ℤ × ℤ) : Family →L[ℂ] Family :=
  mulRightCLM (familyAtom (0,p))

theorem regeneratedInverse_commutes_parameters (p : ℤ × ℤ) :
    regeneratedInverse.comp (parameterShift p) = (parameterShift p).comp regeneratedInverse := by
  apply continuousLinearMap_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply, parameterShift, mulRightCLM_apply,
    single_mul_single, one_mul]
  exact regeneratedInverse_atom_shift n p

theorem paramShift_norm (p : ℤ × ℤ) (u : Family) : ‖parameterShift p u‖ = ‖u‖ := by
  have hle (q : ℤ × ℤ) (v : Family) : ‖parameterShift q v‖ ≤ ‖v‖ := by
    simp only [parameterShift, mulRightCLM_apply]
    exact (norm_mul_le _ _).trans (by rw [norm_familyAtom, mul_one])
  apply le_antisymm (hle p u)
  have h := hle (-p) (parameterShift p u)
  have he : parameterShift (-p) (parameterShift p u) = u := by
    simp only [parameterShift, mulRightCLM_apply, mul_assoc, single_mul_single, one_mul]
    rw [show ((0,p) + (0,-p) : Grid) = 0 by simp, ← one_eq_single_zero, mul_one]
  rwa [he] at h

theorem preconditionedLinear_commutes_parameters (p : ℤ × ℤ) :
    preconditionedLinear.comp (parameterShift p) = (parameterShift p).comp preconditionedLinear := by
  apply continuousLinearMap_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply, parameterShift, mulRightCLM_apply,
    single_mul_single, one_mul]
  have hk : (n+(0,p)).1 = n.1 := add_zero _
  by_cases hn : n.1.natAbs ≤ 20
  · have hm : (n+(0,p)).1.natAbs ≤ 20 := by simpa only [hk] using hn
    rw [preconditionedLinear_head _ hm, preconditionedLinear_head _ hn, hk,
      regeneratedInverse_atom_shift, smul_mul_assoc]
  · have h' : 20 < n.1.natAbs := lt_of_not_ge hn
    have hm : 20 < (n+(0,p)).1.natAbs := by simpa only [hk] using h'
    rw [preconditionedLinear_high _ hm, preconditionedLinear_high _ h',
      single_mul_single, one_mul]

theorem preconditionedDG_parameterShift (p : ℤ × ℤ) (u v : Family) :
    preconditionedDG u (parameterShift p v) = parameterShift p (preconditionedDG u v) := by
  have hL := congrArg (fun L : Family →L[ℂ] Family => L v)
    (preconditionedLinear_commutes_parameters p)
  have hA := congrArg (fun L : Family →L[ℂ] Family => L ((chartBeta * (1-3*u^2))*v))
    (regeneratedInverse_commutes_parameters p)
  simp only [ContinuousLinearMap.comp_apply, parameterShift, mulRightCLM_apply] at hL hA
  simp only [preconditionedDG, ContinuousLinearMap.comp_apply, add_apply, parameterShift,
    mulRightCLM_apply, mulLeftCLM_apply]
  rw [hL, ← mul_assoc, hA, add_mul]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
