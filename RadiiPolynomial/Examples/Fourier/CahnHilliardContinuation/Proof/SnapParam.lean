import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapAtoms
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.TranslatedCoeff

/-! The snapped inverse acts linearly over finite parameter polynomials.
This determines the inverse action on the exact raw residual rows. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg Finset

theorem snappedInverse_commutes_parameterShift (p : ℤ×ℤ) :
    snappedInverse.comp (parameterShift p) = (parameterShift p).comp snappedInverse := by
  apply continuousLinearMap_ext
  intro n
  simp only [ContinuousLinearMap.comp_apply, parameterShift, mulRightCLM_apply,
    single_mul_single, mul_one]
  have hk : (n+((0,p):Grid)).1 = n.1 := add_zero _
  by_cases hn : n.1.natAbs ≤ 20
  · have h' : (n+((0,p):Grid)).1.natAbs ≤ 20 := by simpa only [hk] using hn
    rw [snappedInverse_atom_head _ h', snappedInverse_atom_head _ hn, hk, mul_assoc,
      single_mul_single, mul_one]
    simp only [Prod.snd_add, Prod.mk_add_mk, zero_add]
  · have hn' : 20 < n.1.natAbs := lt_of_not_ge hn
    have h' : 20 < (n+((0,p):Grid)).1.natAbs := by simpa only [hk] using hn'
    rw [snappedInverse_atom_tail _ h', snappedInverse_atom_tail _ hn']
    simp only [snappedTail, diagCLM_single, snappedTailSymbol, hk, single_mul_single, mul_one]

theorem snappedInverse_parameterShift_apply (p : ℤ×ℤ) (v : Family) :
    snappedInverse (v * familyAtom (0,p)) = snappedInverse v * familyAtom (0,p) :=
  congrArg (fun f : Family →L[ℂ] Family => f v) (snappedInverse_commutes_parameterShift p)

set_option maxRecDepth 2048 in
theorem snappedInverse_mul_param_poly
    (x : Family) (o : Grid) (P : Poly3)
    (ho : o.1 = 0) (hP : ∀ i ∈ P.coeff.support, i.1 = 0) :
    snappedInverse (x*realizedShift o P) = snappedInverse x*realizedShift o P := by
  rw [realizedShift_finite, Finset.mul_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let j := natGrid i-o
  have hj : j.1 = 0 := by simp [j,natGrid,Prod.fst_sub,ho,hP i hi]
  have hJ : j = (0,j.2) := by
    rcases j with ⟨a,b⟩
    simp_all
  change snappedInverse (x*single j (P.coeff i : ℂ)) =
    snappedInverse x*single j (P.coeff i : ℂ)
  rw [single_smul,mul_smul_comm,map_smul,mul_smul_comm]
  rw [hJ, snappedInverse_parameterShift_apply]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
