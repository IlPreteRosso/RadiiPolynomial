import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.MultiplierCoefficients
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedExceptional
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FoldedRows

/-! The snapped Jacobian's raw cosine columns, before multiplication
by the finite approximate inverse. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem b_even (k n m : ℤ) :
    derivativeCoeff (-k) n m = derivativeCoeff k n m := by simp [derivativeCoeff]

private theorem b_nat_abs (k n m : ℤ) :
    derivativeCoeff (k.natAbs:ℤ) n m = derivativeCoeff k n m := by
  simp [derivativeCoeff,Int.natAbs_abs]

def multiplierResponse (j : ℕ) : Family :=
  multiplier snapApproximation * evenSpatialAtom j

set_option maxRecDepth 2048 in
theorem multiplierResponse_coeff (j : ℕ) (k n m : ℤ) :
    toRealSeq (multiplierResponse j) (k,n,m) =
      ((derivativeCoeff ((k.natAbs:ℤ)-j) n m +
          (if j=0 then 0 else derivativeCoeff ((k.natAbs:ℤ)+j) n m) : ℤ) : ℂ) /
        derivativeDenom := by
  by_cases h0 : j=0
  · subst j
    rw [multiplierResponse,evenSpatialAtom,ite_eq_left rfl,mul_one,multiplierSnap_coeff]
    simp only [Nat.cast_zero,sub_zero,ite_true,add_zero,b_nat_abs]
  · rw [multiplierResponse,evenSpatialAtom,ite_eq_right h0,mul_add,toRealSeq_add,Pi.add_apply,
      toRealSeq_mul_single,toRealSeq_mul_single,mul_one,mul_one]
    simp only [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,multiplierSnap_coeff,ite_eq_right h0,Int.cast_add,add_div]
    obtain h | h := Int.natAbs_eq k
    · rw [← h]
    · have h₁ : k-(j:ℤ) = -((k.natAbs:ℤ)+j) := by omega
      have h₂ : k+(j:ℤ) = -((k.natAbs:ℤ)-j) := by omega
      rw [h₁,h₂,b_even,b_even,add_comm]

theorem lapCosineCol (j : ℕ) (hj : j≤20) (k n m : ℤ) :
    toRealSeq (boundedLaplacian piSquareQ (evenSpatialAtom j)) (k,n,m) =
      if k.natAbs=j ∧ n=0 ∧ m=0 then -(piSquareQ : ℂ)*(j:ℂ)^2 else 0 := by
  rw [boundedLaplacian_coeff]
  by_cases h0 : j=0
  · subst j
    rw [evenSpatialAtom,ite_eq_left rfl,one_eq_single_zero,toRealSeq_single]
    by_cases hk : (k,n,m)=(0:Grid)
    · have h0 : k=0 ∧ n=0 ∧ m=0 := by simpa using hk
      simp [h0.1,h0.2.1,h0.2.2]
    · by_cases h : k.natAbs=0 ∧ n=0 ∧ m=0
      · have he : (k,n,m)=(0:Grid) := by simp [Int.natAbs_eq_zero.mp h.1,h.2.1,h.2.2]
        exact False.elim (hk he)
      · simp [hk]
  · rw [evenSpatialAtom,ite_eq_right h0,toRealSeq_add,Pi.add_apply,toRealSeq_single,toRealSeq_single]
    by_cases hk : k.natAbs=j ∧ n=0 ∧ m=0
    · rw [ite_eq_left hk,ite_eq_left (by simpa only [Prod.fst,hk.1] using hj)]
      have hp : k=(j:ℤ) ∨ k=-(j:ℤ) :=
        Int.natAbs_eq_natAbs_iff.mp (by simpa using hk.1)
      rcases hp with hp | hp
      · simp [hp,hk.2.1,hk.2.2,h0]
      · simp [hp,hk.2.1,hk.2.2,h0]
    · have hn₁ : (k,n,m)≠((j:ℤ),0,0) := by
        intro h
        have hk' : k = (j:ℤ) :=
          @congrArg Grid ℤ (k,n,m) ((j:ℤ),0,0) Prod.fst h
        have hp := @congrArg Grid (ℤ×ℤ) (k,n,m) ((j:ℤ),0,0) Prod.snd h
        apply hk
        exact ⟨by simp [hk'], congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      have hn₂ : (k,n,m)≠(-(j:ℤ),0,0) := by
        intro h
        have hk' : k = -(j:ℤ) :=
          @congrArg Grid ℤ (k,n,m) (-(j:ℤ),0,0) Prod.fst h
        have hp := @congrArg Grid (ℤ×ℤ) (k,n,m) (-(j:ℤ),0,0) Prod.snd h
        apply hk
        exact ⟨by simp [hk'],congrArg Prod.fst hp,congrArg Prod.snd hp⟩
      simp [hk,hn₁,hn₂]

def rawJacColumn (j : ℕ) : Family :=
  boundedLaplacian piSquareQ (evenSpatialAtom j) + multiplierResponse j

set_option maxRecDepth 2048 in
theorem rawJacColumn_coeff (j : ℕ) (hj : j≤20) (k n m : ℤ) :
    toRealSeq (rawJacColumn j) (k,n,m) =
      (rawDerivAt k.natAbs j n m : ℂ)/derivativeDenom := by
  rw [rawJacColumn,toRealSeq_add,Pi.add_apply,lapCosineCol _ hj,multiplierResponse_coeff]
  by_cases h : k.natAbs=j ∧ n=0 ∧ m=0
  · rw [ite_eq_left h]
    simp only [rawDerivAt,ite_eq_left h,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
    have hD : (derivativeDenom:ℂ)≠0 := by norm_num [derivativeDenom,scale]
    have hS : (scale:ℂ)≠0 := by norm_num [scale]
    simp only [piSquareQ,derivativeDenom,Complex.ofReal_div,Complex.ofReal_intCast,
      Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
    field_simp [hS]
    push_cast
    ring
  · simp [rawDerivAt,h]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
