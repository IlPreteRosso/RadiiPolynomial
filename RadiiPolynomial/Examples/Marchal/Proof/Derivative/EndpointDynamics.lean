import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointAnchors
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreBounds

/-! The exact Lagrange state satisfies the ten bounded fibre rows. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal Metric
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

private theorem fibreDelta_smul (s : ℝ) (c : ℂ) (x : FourierL1 sourceWeight) :
    fibreDelta s (c • x)=c • fibreDelta s x := by
  unfold fibreDelta
  rw [map_smul,smul_sub]

theorem exactEndpoint_boundedRaw :
    ∀ j, fibreBoundedRaw Real.pi exactEndpointFibre j=0 := by
  let x := exactEndpointRows
  have hπ : (((1-Real.cos Real.pi)/2:ℝ):ℂ) • (1:FourierL1 sourceWeight)=1 := by
    rw [Real.cos_pi]
    norm_num
  have hForce (i : Fin 10) (hi : i=3 ∨ i=4 ∨ i=5) :
      (x 9)^3*fibreDelta 1 (x i)+fibreReflect ((x 9)^3)*fibreDelta 2 (x i)=x i := by
    apply endpoint_reflected_gravity
    intro k hk
    rw [exactEndpoint_coefficient]
    rcases hi with rfl|rfl|rfl <;>
      simp [endpointAxes,show k.natAbs≠1 by omega,show k.natAbs≠2 by omega] <;> rfl
  have h3 : fibreFiniteDeriv (x 3)=x 6 := by
    change fibreFiniteDeriv ((triangleRadius:ℂ) • endpointCos 2)=
      (-2*(triangleRadius:ℂ)) • endpointSin 2
    rw [map_smul,endpoint_fibreDeriv_cos _ (by decide),smul_smul]
    norm_num
    all_goals ring
  have h4 : fibreFiniteDeriv (x 4)=x 7 := by
    change fibreFiniteDeriv ((triangleRadius:ℂ) • endpointSin 2)=
      (2*(triangleRadius:ℂ)) • endpointCos 2
    rw [map_smul,endpoint_fibreDeriv_sin _ (by decide),smul_smul]
    norm_num
    all_goals ring
  have h5 : fibreFiniteDeriv (x 5)=x 8 := by
    change fibreFiniteDeriv (endpointCos 1)=-endpointSin 1
    rw [endpoint_fibreDeriv_cos _ (by decide)]
    norm_num
  have hx6 : x 6=(-2:ℂ) • x 4 := by
    change (-2*(triangleRadius:ℂ)) • endpointSin 2=(-2:ℂ) • ((triangleRadius:ℂ) • endpointSin 2)
    rw [smul_smul]
  have hx7 : x 7=(2:ℂ) • x 3 := by
    change (2*(triangleRadius:ℂ)) • endpointCos 2=(2:ℂ) • ((triangleRadius:ℂ) • endpointCos 2)
    rw [smul_smul]
  have hTwo : algebraMap ℂ (FourierL1 sourceWeight) (2:ℂ)=2 := map_ofNat _ _
  have hd6 : fibreFiniteDeriv (x 6)=-(2*x 7) := by
    rw [hx6,map_smul,h4]
    simp [Algebra.smul_def,hTwo]
  have hd7 : fibreFiniteDeriv (x 7)=2*x 6 := by
    rw [hx7,map_smul,h3]
    simp [Algebra.smul_def,hTwo]
  have hd8 : fibreFiniteDeriv (x 8)= -x 5 := by
    change fibreFiniteDeriv (-endpointSin 1)= -endpointCos 1
    rw [map_neg,endpoint_fibreDeriv_sin _ (by decide)]
    norm_num
  have hd9 : fibreFiniteDeriv (x 9)=0 := endpoint_fibreDeriv_const _
  have hAt : fibreAtTimeZero (x 5)=1 := by
    change fibreAtTimeZero (endpointCos 1)=_
    rw [fibreAtTimeZero,ContinuousLinearMap.smulRight_apply]
    change scalarTimeEval 0 (endpointCos 1) • single 0 1=_
    rw [endpoint_eval_cos]
    norm_num
    exact one_eq_single_zero.symm
  have hMean : fibreMean (x 3)=0 := by
    apply ext_toRealSeq
    funext n
    rw [fibreMean,toRealSeq_diagCLM,toRealSeq_zero,Pi.zero_apply]
    split_ifs with hn
    · subst n
      change (1:ℂ)*toRealSeq ((triangleRadius:ℂ) • endpointCos 2) 0=0
      rw [toRealSeq_smul,Pi.smul_apply,endpoint_cos_modes]
      norm_num
    · exact zero_mul _
  have hDist : fibreAtTimeZero ((x 9)^2*((fibreDelta 1 (x 3))^2+
      (fibreDelta 1 (x 4))^2+x 0*(fibreDelta 1 (x 5))^2))=1 := by
    have h0 : x 0=0 := rfl
    rw [h0,zero_mul,add_zero]
    exact endpoint_anchor_distance
  have hW : fibreDelta 1 (x 3)*fibreDelta 1 (x 6)+fibreDelta 1 (x 4)*fibreDelta 1 (x 7)+
      x 0*fibreDelta 1 (x 5)*fibreDelta 1 (x 8)=0 := by
    have h0 : x 0=0 := rfl
    rw [h0,zero_mul,zero_mul,add_zero,hx6,hx7,fibreDelta_smul,fibreDelta_smul]
    simp [Algebra.smul_def]
    ring
  have h0 : x 0=0 := rfl
  have h1 : x 1=0 := rfl
  have h2 : x 2=0 := rfl
  let omegaPi : FourierL1 sourceWeight := (((1-Real.cos Real.pi)/2:ℝ):ℂ) • (1:FourierL1 sourceWeight)
  have hwPi : omegaPi=1 := hπ
  let d := fibreDelta 1
  let gravity (i : Fin 10) := (x 9)^3*d (x i)+fibreReflect ((x 9)^3)*fibreDelta 2 (x i)
  intro j
  fin_cases j
  · change 0+(fibreAtTimeZero (x 5)-1)=0
    rw [hAt,sub_self,add_zero]
  · change 0+fibreMean (x 3)=0
    rw [hMean,add_zero]
  · change 0+(fibreAtTimeZero ((x 9)^2*((d (x 3))^2+(d (x 4))^2+x 0*(d (x 5))^2))-1)=0
    rw [hDist,sub_self,add_zero]
  · change fibreFiniteDeriv (x 6)+(x 1-omegaPi^2*x 3+2*omegaPi*x 7+gravity 3)=0
    rw [hd6,hwPi,h1,show gravity 3=x 3 from hForce 3 (Or.inl rfl)]
    ring
  · change fibreFiniteDeriv (x 7)+(-(omegaPi^2*x 4)-2*omegaPi*x 6+gravity 4)=0
    rw [hd7,hwPi,show gravity 4=x 4 from hForce 4 (Or.inr (Or.inl rfl))]
    ring
  · change fibreFiniteDeriv (x 8)+gravity 5=0
    rw [hd8,show gravity 5=x 5 from hForce 5 (Or.inr (Or.inr rfl)),neg_add_cancel]
  · change fibreFiniteDeriv (x 3)+-x 6=0
    rw [h3,add_neg_cancel]
  · change fibreFiniteDeriv (x 4)+-x 7=0
    rw [h4,add_neg_cancel]
  · change fibreFiniteDeriv (x 5)+-x 8=0
    rw [h5,add_neg_cancel]
  · change fibreFiniteDeriv (x 9)+(x 2+(x 9)^3*
      (d (x 3)*d (x 6)+d (x 4)*d (x 7)+x 0*d (x 5)*d (x 8)))=0
    rw [hd9,h2,hW,mul_zero,add_zero,add_zero]


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
