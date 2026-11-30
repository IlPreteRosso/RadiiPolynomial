import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Analytic

/-! From the exact mode equation to the ordinary steady profile.
The equation supplies the second summable Fourier moment. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open Set RadiiPolynomial RadiiPolynomial.lpOneAlg Complex RadiiPolynomial.Fourier
open scoped ComplexConjugate
set_option maxRecDepth 4096

private theorem spatial_coeff_summable (v : Spatial) : Summable (fun k => ‖toRealSeq v k‖) := by
  apply (summable_norm v).congr
  intro k
  rw [lpOneAlg.norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one]

private def spatialEval (t : ℝ) : Spatial →A[ℂ] ℂ :=
  liftAlgHom (fun k : ℤ => Complex.exp (k*t*I)) 1
    (fun n => by rw [norm_exp_mul_I,WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one])
    (by simp)
    (fun m n => by push_cast; rw [← Complex.exp_add]; congr 1; ring)

private theorem evalRealization (v : Spatial) (t : ℝ) :
    spatialEval t v = realization (toRealSeq v) t := rfl

private theorem evalConstant (t c : ℝ) : spatialEval t (spatialConstant c) = c := by
  rw [spatialConstant,map_smul,map_one,smul_eq_mul,mul_one]

private theorem nonlinear_profile (p : Point) (v : Spatial) (hv : CosineSpatial v) (y : ℝ) :
    (realization (toRealSeq (nonlinear p v)) (Real.pi*y)).re =
      p.2*(profile v y-(profile v y)^3-p.1) := by
  have he : ∀ n, toRealSeq v (-n) = conj (toRealSeq v n) := by
    intro n
    rw [hv.1]
    apply Complex.ext
    · simp
    · simp [hv.2 n]
  have h : spatialEval (Real.pi*y) v = (profile v y:ℂ) := by
    rw [evalRealization,profile,ofReal_realRealization he]
  rw [←evalRealization,nonlinear,map_mul,map_sub,map_sub,map_pow,evalConstant,evalConstant,h]
  norm_num [←Complex.ofReal_sub,←Complex.ofReal_pow,←Complex.ofReal_mul]

private theorem second_mode (p : Point) (v : Spatial) (hs : SteadyMode p v) :
    (((Real.pi^2 : ℝ):ℂ) • derivCoeff (derivCoeff (toRealSeq v))) = - toRealSeq (nonlinear p v) := by
  funext k
  have h : lap k * toRealSeq v k = -toRealSeq (nonlinear p v) k :=
    eq_neg_of_add_eq_zero_left (hs k)
  rw [Pi.smul_apply,Pi.neg_apply,← h,lap]
  simp only [Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_intCast,
    smul_eq_mul,derivCoeff]
  linear_combination (Real.pi:ℂ) ^ 2 * (k:ℂ)^2 * toRealSeq v k * (Complex.I_sq)

private theorem second_summable (p : Point) (v : Spatial) (hs : SteadyMode p v) :
    Summable (fun k => ‖derivCoeff (derivCoeff (toRealSeq v)) k‖) := by
  have H := (spatial_coeff_summable (nonlinear p v)).mul_left ((Real.pi^2)⁻¹)
  apply H.congr
  intro k
  have h := congrArg (fun x : ℤ → ℂ => ‖x k‖) (second_mode p v hs)
  simp only [Pi.smul_apply,Pi.neg_apply,norm_smul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg Real.pi)] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero),one_mul]

private theorem profile_first (v : Spatial)
    (hm : Summable (fun k => ‖derivCoeff (toRealSeq v) k‖)) (y : ℝ) :
    HasDerivAt (profile v)
      (Real.pi * realRealization (derivCoeff (toRealSeq v)) (Real.pi*y)) y := by
  have h := (hasDerivAt_realRealization hm (Real.pi*y)).comp y
    ((hasDerivAt_id y).const_mul Real.pi)
  change HasDerivAt (profile v)
    (realRealization (derivCoeff (toRealSeq v)) (Real.pi*y) * (Real.pi*1)) y at h
  rwa [mul_one,mul_comm] at h

private theorem reflection_neumann (f : ℝ → ℝ) (a : ℝ)
    (h : DifferentiableAt ℝ f a) (he : ∀ y, f (2*a-y)=f y) : deriv f a=0 := by
  have h1 : HasDerivAt (fun y => 2*a-y) (-1) a := by
    change HasDerivAt ((fun _ : ℝ => 2*a) - id) _ a
    simpa only [zero_sub] using (hasDerivAt_const a (2*a)).sub (hasDerivAt_id a)
  have hpos : 2*a-a=a := by ring
  have h' : HasDerivAt f (deriv f a) (2*a-a) := by rw [hpos]; exact h.hasDerivAt
  have h2 := h'.comp a h1
  have heq : (fun y => f (2*a-y))=f := funext he
  change HasDerivAt (fun y => f (2*a-y)) _ a at h2
  rw [heq] at h2
  linarith [h2.deriv]

/-- A real even steady mode solution gives a twice continuously
differentiable Neumann profile solving the stationary equation. -/
theorem steadyMode_classical (p : Point) (v : Spatial)
    (hv : CosineSpatial v) (hs : SteadyMode p v) :
    ContDiff ℝ 2 (profile v) ∧
      deriv (profile v) 0=0 ∧ deriv (profile v) 1=0 ∧
      ∀ y : ℝ, deriv (deriv (profile v)) y +
        p.2*(profile v y - profile v y ^ 3 - p.1) = 0 := by
  let c := toRealSeq v
  have h2 := second_summable p v hs
  have h1 : Summable fun n => ‖derivCoeff c n‖ :=
    summable_norm_of_summable_norm_derivCoeff h2
  have hC : ContDiff ℝ 2 (profile v) :=
    (contDiff_realRealization_of_moment (c := c) (k := 2) h2).comp (contDiff_const.mul contDiff_id)
  have he (y : ℝ) : profile v (-y) = profile v y := by
    unfold profile
    rw [mul_neg]
    exact congrArg Complex.re (realization_neg_of_even hv.1 _)
  have hper (y : ℝ) : profile v (2+y)=profile v y := by
    unfold profile
    have ha : Real.pi*(2+y)=Real.pi*y+2*Real.pi := by ring
    rw [ha,realRealization_periodic]
  refine ⟨hC,reflection_neumann _ _ (profile_first _ h1 0).differentiableAt (by simpa using he),
    reflection_neumann _ _ (profile_first _ h1 1).differentiableAt ?_, ?_⟩
  · intro y
    rw [show (2:ℝ)*1-y=2+(-y) by ring,hper,he]
  · intro y
    have hd : deriv (profile v) = fun z => Real.pi * realRealization (derivCoeff c) (Real.pi*z) :=
      funext (fun z => (profile_first _ h1 z).deriv)
    have hh := ((hasDerivAt_realRealization h2 (Real.pi*y)).comp y
      ((hasDerivAt_id y).const_mul Real.pi)).const_mul Real.pi
    have hd2 : deriv (deriv (profile v)) y =
        Real.pi^2 * realRealization (derivCoeff (derivCoeff c)) (Real.pi*y) := by
      have hder := hh.deriv
      change deriv (fun z => Real.pi * realRealization (derivCoeff c) (Real.pi*z)) y = _ at hder
      rw [hd,hder]
      simp only [mul_one]
      ring
    rw [hd2, ← nonlinear_profile _ _ hv]
    have H := congrArg (fun d : ℤ → ℂ => (realization d (Real.pi*y)).re) (second_mode p v hs)
    have hh' : Real.pi^2 * realRealization (derivCoeff (derivCoeff c)) (Real.pi*y) =
        -(realization (toRealSeq (nonlinear p v)) (Real.pi*y)).re := by
      simpa only [c,realRealization,realization_smul,realization_neg,Complex.re_ofReal_mul,Complex.neg_re] using H
    linarith

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
