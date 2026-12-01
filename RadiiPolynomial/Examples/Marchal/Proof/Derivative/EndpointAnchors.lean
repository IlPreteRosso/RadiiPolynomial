import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointCertificate
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointGravityAlgebra

/-! The selected endpoint satisfies both normalization anchors with the
actual rotating triangle and the cosine vertical mode. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem scalarTimeEval_single (t : ℝ) (k : ℤ) (a : ℂ) :
    scalarTimeEval t (single k a)=a*phase t k := by
  rw [single_smul,map_smul,scalarTimeEval,liftAlgHom_single,smul_eq_mul]

theorem scalarTimeEval_fibreShift (t s : ℝ) (f : FourierL1 sourceWeight) :
    scalarTimeEval t (fibreShift s f)=scalarTimeEval (t+s) f := by
  have h : (scalarTimeEval t).toContinuousLinearMap.comp (fibreShift s)=
      (scalarTimeEval (t+s)).toContinuousLinearMap := by
    apply continuousLinearMap_ext
    intro k
    change scalarTimeEval t (fibreShift s (single k 1))=scalarTimeEval (t+s) (single k 1)
    rw [fibreShift,diagCLM_single,mul_one,scalarTimeEval_single,scalarTimeEval_single,
      phase_additive_time]
    ring
  exact DFunLike.congr_fun h f

theorem scalarTimeEval_fibreDelta (t s : ℝ) (f : FourierL1 sourceWeight) :
    scalarTimeEval t (fibreDelta s f)=scalarTimeEval t f-scalarTimeEval (t+s*angle) f := by
  rw [fibreDelta,map_sub,scalarTimeEval_fibreShift]

theorem endpoint_eval_cos (k : ℤ) (t : ℝ) :
    scalarTimeEval t (endpointCos k)=(Real.cos ((k:ℝ)*t):ℂ) := by
  rw [endpointCos,map_add,scalarTimeEval_single,scalarTimeEval_single,Complex.ofReal_cos]
  unfold phase Complex.cos
  push_cast
  rw [show -(k:ℂ)*(t:ℂ)*I= -((k:ℂ)*(t:ℂ)*I) by ring]
  ring

theorem endpoint_eval_sin (k : ℤ) (t : ℝ) :
    scalarTimeEval t (endpointSin k)=(Real.sin ((k:ℝ)*t):ℂ) := by
  rw [endpointSin,map_add,scalarTimeEval_single,scalarTimeEval_single,Complex.ofReal_sin]
  unfold phase Complex.sin
  push_cast
  rw [show -(k:ℂ)*(t:ℂ)*I= -((k:ℂ)*(t:ℂ)*I) by ring]
  ring

theorem endpoint_horizontal_read (t : ℝ) :
    scalarTimeEval t (exactEndpointRows 3)+I*scalarTimeEval t (exactEndpointRows 4)=
      triangleLoop 2 t := by
  change scalarTimeEval t ((triangleRadius:ℂ) • endpointCos 2)+
    I*scalarTimeEval t ((triangleRadius:ℂ) • endpointSin 2)=_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,endpoint_eval_cos,endpoint_eval_sin,
    Complex.ofReal_cos,Complex.ofReal_sin]
  unfold triangleLoop phase Complex.cos Complex.sin
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem endpoint_distanceSquare_norm (t : ℝ) :
    (scalarTimeEval t (fibreDelta 1 (exactEndpointRows 3)))^2+
      (scalarTimeEval t (fibreDelta 1 (exactEndpointRows 4)))^2=
    ((‖triangleLoop 2 t-triangleLoop 2 (t+angle)‖^2:ℝ):ℂ) := by
  have hx (s : ℝ) : scalarTimeEval s (exactEndpointRows 3)=
      ((triangleRadius*Real.cos (2*s):ℝ):ℂ) := by
    change scalarTimeEval s ((triangleRadius:ℂ) • endpointCos 2)=_
    rw [map_smul,smul_eq_mul,endpoint_eval_cos]
    norm_num
  have hy (s : ℝ) : scalarTimeEval s (exactEndpointRows 4)=
      ((triangleRadius*Real.sin (2*s):ℝ):ℂ) := by
    change scalarTimeEval s ((triangleRadius:ℂ) • endpointSin 2)=_
    rw [map_smul,smul_eq_mul,endpoint_eval_sin]
    norm_num
  simp only [scalarTimeEval_fibreDelta,one_mul]
  have h : triangleLoop 2 t-triangleLoop 2 (t+angle)=
      (((triangleRadius*Real.cos (2*t))-(triangleRadius*Real.cos (2*(t+angle))):ℝ):ℂ)+
      I*(((triangleRadius*Real.sin (2*t))-(triangleRadius*Real.sin (2*(t+angle))):ℝ):ℂ) := by
    rw [←endpoint_horizontal_read,←endpoint_horizontal_read,hx,hy,hx,hy]
    push_cast
    ring
  have hNorm (a b : ℝ) : ‖(a:ℂ)+I*(b:ℂ)‖^2=a^2+b^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [Complex.mul_re,Complex.mul_im,pow_two]
  rw [h,hNorm,hx,hx,hy,hy,←Complex.ofReal_sub,←Complex.ofReal_sub,
    ←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]

theorem endpoint_anchor_distance :
    fibreAtTimeZero ((exactEndpointRows 9)^2 *
      ((fibreDelta 1 (exactEndpointRows 3))^2+(fibreDelta 1 (exactEndpointRows 4))^2))=1 := by
  rw [fibreAtTimeZero,ContinuousLinearMap.smulRight_apply]
  change scalarTimeEval 0 ((exactEndpointRows 9)^2*
    ((fibreDelta 1 (exactEndpointRows 3))^2+(fibreDelta 1 (exactEndpointRows 4))^2)) • single 0 1=_
  rw [map_mul,map_pow,map_add,map_pow,map_pow,
    endpoint_distanceSquare_norm]
  have hw : scalarTimeEval 0 (exactEndpointRows 9)=((triangleRadius^2:ℝ):ℂ) := by
    change scalarTimeEval 0 (single 0 ((triangleRadius:ℂ)^2))=_
    rw [scalarTimeEval_single]
    simp [phase]
  rw [hw,←Complex.ofReal_pow,←Complex.ofReal_mul]
  let A : ℝ := (triangleRadius^2)^2 * ‖triangleLoop 2 0-triangleLoop 2 (0+angle)‖^2
  have hA : 0≤A := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCube : A^3=1 := by
    have hSide := triangle_side_cube 2 (by decide) 0 1 (Or.inl rfl)
    norm_num at hSide
    have hFactors : A^3= (triangleRadius^6)^2 *
        (‖triangleLoop 2 0-triangleLoop 2 (0+angle)‖^3)^2 := by
      unfold A
      ring
    rw [hFactors,zero_add,hSide]
    have hSq := congrArg (fun r : ℝ => r^2) triangleRadius_six
    linear_combination hSq
  have hSel : A=(1:ℝ) := by
    have h := pow_le_pow_iff_left₀ hA (by norm_num : (0:ℝ)≤1) (by decide : 3≠0)
    have h' := pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤1) hA (by decide : 3≠0)
    exact le_antisymm (h.mp (by rw [hCube,one_pow])) (h'.mp (by rw [hCube,one_pow]))
  change ((A:ℝ):ℂ) • (single (0:ℤ) (1:ℂ):FourierL1 sourceWeight)=_
  rw [hSel,Complex.ofReal_one,one_smul,one_eq_single_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
