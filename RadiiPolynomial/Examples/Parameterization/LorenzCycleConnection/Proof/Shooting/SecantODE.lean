import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FlowError

/-! For a quadratic vector field, a same-time secant obeys the
linear equation along the midpoint of its two actual paths. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric Matrix Finset

def lorenzMatrix (x : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-10,10,0], ![28-x 2,-1,-x 0], ![x 1,x 0,-(8/3)]]

def lorenzLinear (x : Spatial) : Spatial →L[ℝ] Spatial := matrixOperator (lorenzMatrix x)

def midpoint (x y : Spatial) : Spatial := fun i => (x i+y i)/2

theorem lorenzLinear_apply (x v : Spatial) :
    lorenzLinear x v =
      ![10*(v 1-v 0), (28-x 2)*v 0-v 1-x 0*v 2,
        x 1*v 0+x 0*v 1-(8/3)*v 2] := by
  funext i
  rw [lorenzLinear,matrixOperator_apply]
  fin_cases i <;> simp [lorenzMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem midpoint_secant (x y : Spatial) :
    lorenz x-lorenz y=lorenzLinear (midpoint x y) (x-y) := by
  rw [lorenzLinear_apply]
  funext i
  fin_cases i <;> simp [lorenz,midpoint,Pi.sub_apply] <;> ring

theorem norm_lorenzLinear_le {x : Spatial} (hx : ∀ i, |x i|≤64) :
    ‖lorenzLinear x‖ ≤ 160 := by
  apply matrix_opNorm_le_rows _ _ (by norm_num)
  intro i
  fin_cases i
  · norm_num [lorenzMatrix,Fin.sum_univ_succ]
  · simp [lorenzMatrix,Fin.sum_univ_succ]
    have h : |28-x 2| ≤ 28+|x 2| := by simpa using abs_sub (28:ℝ) (x 2)
    linarith only [h,hx 2,hx 0]
  · simp [lorenzMatrix,Fin.sum_univ_succ]
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤8/3)]
    linarith only [hx 1,hx 0]

private theorem matrixOperator_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matrixOperator (A-B)=matrixOperator A-matrixOperator B := by
  ext x i
  simp only [matrixOperator_apply,Matrix.sub_mulVec,_root_.sub_apply,Pi.sub_apply]

theorem norm_lorenzLinear_sub_le (x y : Spatial) :
    ‖lorenzLinear x-lorenzLinear y‖ ≤ 2*‖x-y‖ := by
  rw [lorenzLinear,lorenzLinear,←matrixOperator_sub]
  have h (j : Fin 3) : |x j-y j|≤‖x-y‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
  apply matrix_opNorm_le_rows _ _ (by positivity)
  intro i
  simp only [Fin.sum_univ_succ,Matrix.sub_apply,Fin.sum_univ_zero]
  fin_cases i
  · simp [lorenzMatrix]
  · simp [lorenzMatrix]
    have he : y 2-x 2=-(x 2-y 2) := by ring
    have hf : -x 0+y 0=-(x 0-y 0) := by ring
    rw [he,hf,abs_neg,abs_neg]
    linarith only [h 2,h 0]
  · simp [lorenzMatrix]
    linarith only [h 1,h 0]

/-- A residual-controlled approximation to the same-time secant.
No derivative of the flow with respect to its initial condition is used. -/
theorem secant_residual_error
    {u v z z' : ℝ → Spatial} {h ε : ℝ}
    (h₀ : 0≤h) (h₁ : h≤(timeCapQ:ℝ)) (hε : 0≤ε)
    (hz₀ : z 0=u 0-v 0)
    (hu : ∀ t ∈ unitTime, HasDerivWithinAt u (h • lorenz (u t)) unitTime t ∧ ∀ i, |u t i| ≤ 64)
    (hv : ∀ t ∈ unitTime, HasDerivWithinAt v (h • lorenz (v t)) unitTime t ∧ ∀ i, |v t i| ≤ 64)
    (hz : ∀ t ∈ unitTime, HasDerivWithinAt z (z' t) unitTime t)
    (hres : ∀ t ∈ unitTime,
      ‖z' t - h • lorenzLinear (midpoint (u t) (v t)) (z t)‖ ≤ ε)
    {t : ℝ} (ht : t∈unitTime) : ‖u t-v t-z t‖ ≤ 9*ε := by
  let e := fun s => u s-v s-z s
  let e' := fun s => h • lorenz (u s)-h • lorenz (v s)-z' s
  have h_e : e 0=0 := by simp [e,hz₀]
  apply unit_error_le hε (e:=e) (e':=e') h_e
    (fun s hs => (((hu s hs).1.sub (hv s hs).1).sub (hz s hs))) _ ht
  intro s hs
  let L := lorenzLinear (midpoint (u s) (v s))
  have hL : ‖L‖≤160 := by
    apply norm_lorenzLinear_le
    intro i
    rw [midpoint,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((abs_add_le _ _).trans (by linarith [(hu s hs).2 i,(hv s hs).2 i]))
  have he : e' s = h • L (e s) - (z' s-h • L (z s)) := by
    change h • lorenz (u s)-h • lorenz (v s)-z' s =
      h • L (u s-v s-z s) - (z' s-h • L (z s))
    rw [←smul_sub,midpoint_secant]
    change h • L (u s-v s)-z' s = _
    simp only [map_sub,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hres s hs))
  rw [norm_smul,Real.norm_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) h₀).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num [timeCapQ] at h₁
  linarith

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
