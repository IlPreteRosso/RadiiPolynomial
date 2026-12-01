import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointCertificate
import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointCertificate
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreResidualReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreShape

/-! The horizontal normalization uses the exact cyclic multiplier from
the fixed Lagrange endpoint certificate. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem fibreDelta_coeff (s : ℝ) (a : FourierL1 sourceWeight) (k : ℤ) :
    toRealSeq (fibreDelta s a) k=(1-phase (s*angle) k)*toRealSeq a k := by
  rw [fibreDelta,fibreShift,toRealSeq_sub,Pi.sub_apply,toRealSeq_diagCLM]
  ring

theorem endpoint_cyclic_gravity (a : FourierL1 sourceWeight)
    (h : ∀ k, 3∣k → toRealSeq a k=0) :
    (1/3:ℂ) • (fibreDelta 1 a+fibreDelta 2 a)=a := by
  apply ext_toRealSeq
  funext k
  rw [toRealSeq_smul,Pi.smul_apply,toRealSeq_add,Pi.add_apply,smul_eq_mul,
    fibreDelta_coeff,fibreDelta_coeff,one_mul]
  have he : (1/3:ℂ)*((1-phase angle k)*toRealSeq a k+
      (1-phase (2*angle) k)*toRealSeq a k) =
    ((2-phase angle k-phase (2*angle) k)/3)*toRealSeq a k := by ring
  rw [he,delay_symbol]
  split_ifs with hk
  · rw [h k hk,mul_zero]
  · rw [one_mul]

theorem endpoint_wCube : (exactEndpointRows 9)^3=(1/3:ℂ) • (1:FourierL1 sourceWeight) := by
  change (single 0 ((triangleRadius:ℂ)^2) : FourierL1 sourceWeight)^3=_
  rw [pow_succ,pow_succ,pow_one,single_mul_single,zero_add,single_mul_single,zero_add,
    one_eq_single_zero,←single_smul]
  congr 1
  have h : (3:ℂ)*(triangleRadius:ℂ)^6=1 := by exact_mod_cast triangleRadius_six
  apply mul_left_cancel₀ (show (3:ℂ)≠0 by norm_num)
  linear_combination h

theorem endpoint_reflected_gravity (i : Fin 10)
    (h : ∀ k, 3∣k → toRealSeq (exactEndpointRows i) k=0) :
    (exactEndpointRows 9)^3 * fibreDelta 1 (exactEndpointRows i)+
      fibreReflect ((exactEndpointRows 9)^3)*fibreDelta 2 (exactEndpointRows i)=
    exactEndpointRows i := by
  rw [endpoint_wCube,map_smul,map_one,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,←smul_add]
  exact endpoint_cyclic_gravity _ h

theorem endpoint_cos_modes (k : ℤ) (l : ℤ) :
    toRealSeq (endpointCos k) l=(if l=k then 1/2 else 0)+(if l= -k then 1/2 else 0) := by
  simp only [endpointCos,toRealSeq_add,Pi.add_apply,toRealSeq_single]

theorem endpoint_sin_modes (k : ℤ) (l : ℤ) :
    toRealSeq (endpointSin k) l=(if l=k then -I/2 else 0)+(if l= -k then I/2 else 0) := by
  simp only [endpointSin,toRealSeq_add,Pi.add_apply,toRealSeq_single]

theorem endpoint_fibreDeriv_cos (k : ℤ) (hk : k.natAbs≤70) :
    fibreFiniteDeriv (endpointCos k)= (-(k:ℂ)) • endpointSin k := by
  apply ext_toRealSeq
  funext n
  rw [fibreFiniteDeriv,toRealSeq_diagCLM,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,
    endpoint_cos_modes,endpoint_sin_modes]
  by_cases hp : n=k
  · subst n
    rw [derivSymbol,ite_eq_left hk]
    by_cases h0 : k= -k
    · have hz : k=0 := by omega
      simp [hz]
    · simp [h0]
      ring
  · by_cases hm : n= -k
    · subst n
      rw [derivSymbol,ite_eq_left (by simpa using hk)]
      simp [hp]
      ring
    · simp [hp,hm]

theorem endpoint_fibreDeriv_sin (k : ℤ) (hk : k.natAbs≤70) :
    fibreFiniteDeriv (endpointSin k)= (k:ℂ) • endpointCos k := by
  apply ext_toRealSeq
  funext n
  rw [fibreFiniteDeriv,toRealSeq_diagCLM,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,
    endpoint_cos_modes,endpoint_sin_modes]
  by_cases hp : n=k
  · subst n
    rw [derivSymbol,ite_eq_left hk]
    by_cases h0 : k= -k
    · have hz : k=0 := by omega
      simp [hz]
    · simp [h0]
      ring_nf
      rw [Complex.I_sq]
      ring
  · by_cases hm : n= -k
    · subst n
      rw [derivSymbol,ite_eq_left (by simpa using hk)]
      simp [hp]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [hp,hm]

theorem endpoint_fibreDeriv_const (c : ℂ) :
    fibreFiniteDeriv (single 0 c)=0 := by
  unfold fibreFiniteDeriv
  rw [diagCLM_single]
  rw [show derivSymbol 0=0 by simp [derivSymbol],zero_mul,single_smul,zero_smul]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
