import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.TranslatedCoeff

/-! Exact parameter chart numerator for the snapped residual. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private def betaNine3 : Poly3 :=
  AddMonoidAlgebra.single (0,2,2) 1300 +
  AddMonoidAlgebra.single (0,1,2) (-6) + AddMonoidAlgebra.single (0,3,2) (-6) +
  AddMonoidAlgebra.single (0,2,0) 6 + AddMonoidAlgebra.single (0,2,4) 6 +
  AddMonoidAlgebra.single (0,1,0) 3 + AddMonoidAlgebra.single (0,1,4) 3 +
  AddMonoidAlgebra.single (0,3,0) 3 + AddMonoidAlgebra.single (0,3,4) 3

private def betaExpected (n m : ℕ) : ℤ :=
  if n = 2 then
    if m = 2 then 1300 else if m = 0 ∨ m = 4 then 6 else 0
  else if n = 1 ∨ n = 3 then
    if m = 2 then -6 else if m = 0 ∨ m = 4 then 3 else 0
  else 0

private theorem table_match :
    ∀ n m : Fin 5, betaArray[rawSlot 0 n m]?.getD 0 = betaExpected n m := by native_decide

private theorem betaNine_rect : Rect betaNine3 (0,4,4) := by
  unfold betaNine3
  repeat' apply Rect.add
  all_goals exact (Rect.single _ _).mono (by decide) (by decide) (by decide)

private theorem betaArray_to_nine (hrect : Rect rawBeta3 (0,4,4)) :
    rawBeta3 = betaNine3 := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext i
  rcases i with ⟨k,n,m⟩
  by_cases h : k=0 ∧ n≤4 ∧ m≤4
  · obtain ⟨rfl,hn,hm⟩ := h
    have hc : (0,n,m) ∈ carryBox 149 := by
      change n < 149 ∧ m < 149
      omega
    change (arrayPoly 149 betaArray).coeff (0,n,m) = betaNine3.coeff (0,n,m)
    rw [arrayPoly_coeff_at (by decide), ite_eq_left hc]
    change betaArray[rawSlot 0 n m]?.getD 0 = _
    rw [table_match ⟨n,by omega⟩ ⟨m,by omega⟩]
    interval_cases n <;> interval_cases m <;>
      simp [betaExpected, betaNine3, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply]
  · have hx : (k,n,m) ∉ rawBeta3.coeff.support := by
      intro ha
      have hb := hrect (k,n,m) ha
      apply h
      exact ⟨by simpa using hb.1,hb.2.1,hb.2.2⟩
    have hy : (k,n,m) ∉ betaNine3.coeff.support := by
      intro ha
      have hb := betaNine_rect (k,n,m) ha
      apply h
      exact ⟨by simpa using hb.1,hb.2.1,hb.2.2⟩
    rw [Finsupp.notMem_support_iff.mp hx,Finsupp.notMem_support_iff.mp hy]

private theorem simple_beta_sym :
    (familyAtom (0,0,1) + familyAtom (0,0,-1)) *
      (familyAtom (0,0,1) + familyAtom (0,0,-1)) =
    familyAtom (0,0,2) + familyAtom (0,0,-2) + (2:Family) := by
  simp only [add_mul, mul_add, single_mul_single, mul_one]
  change familyAtom (0,0,2) + familyAtom 0 + (familyAtom 0 + familyAtom (0,0,-2)) = _
  have h : familyAtom (0 : Grid) = (1:Family) := one_eq_single_zero.symm
  rw [h, show (2:Family) = 1+1 by norm_num]
  abel

set_option maxRecDepth 2048 in
theorem betaChart_realizes (hrect : Rect rawBeta3 (0,4,4)) :
    realizedShift (0,2,2) rawBeta3 = (32:ℂ) • chartBeta := by
  rw [betaArray_to_nine hrect]
  simp only [betaNine3, realizedShift_add, realizedShift_single]
  norm_num [natGrid, Prod.mk_sub_mk]
  change (single (0:Grid) (1300:ℂ) : Family) + single (0,-1,0) (-6:ℂ) + single (0,1,0) (-6:ℂ) +
    single (0,0,-2) (6:ℂ) + single (0,0,2) (6:ℂ) +
    single (0,-1,-2) (3:ℂ) + single (0,-1,2) (3:ℂ) +
    single (0,1,-2) (3:ℂ) + single (0,1,2) (3:ℂ) = _
  rw [chartBeta,gen₁,gen₂,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,simple_beta_sym]
  rw [single_smul (0 : Grid) (1300:ℂ), single_smul (0,-1,0) (-6:ℂ),
    single_smul (0,1,0) (-6:ℂ), single_smul (0,0,-2) (6:ℂ), single_smul (0,0,2) (6:ℂ),
    single_smul (0,-1,-2) (3:ℂ), single_smul (0,-1,2) (3:ℂ),
    single_smul (0,1,-2) (3:ℂ), single_smul (0,1,2) (3:ℂ)]
  rw [show (41:Family) = (41:ℂ) • (1:Family) by simp only [Algebra.smul_def,map_ofNat,mul_one],
    show (2:Family) = (2:ℂ) • (1:Family) by simp only [Algebra.smul_def,map_ofNat,mul_one]]
  have h0 : (single (0:Grid) (1:ℂ) : Family) = 1 := one_eq_single_zero.symm
  rw [h0]
  simp only [smul_add,smul_sub,add_mul,mul_add,mul_sub,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,single_mul_single,smul_smul]
  norm_num [Prod.mk_add_mk]
  module

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
