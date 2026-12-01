import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalTail

/-! Quantitative resolvent shift between two Taylor orders. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial

/-- A left preconditioning equation and a Neumann defect give the
homological return with the original forcing norm. -/
theorem return_of_small_defect {ν : PosReal} {ω ell : ℝ} {n : ℕ}
    {B A M : Stage ν→L[ℂ] Stage ν} {q G : ℝ}
    (hA : ‖A‖≤G) (hq : ‖(1 : Stage ν→L[ℂ] Stage ν)-M‖≤q) (hq₁ : q<1)
    (he : ∀ x f : Stage ν, HomologicalEq ω ell n B x f ↔ M x=A f) :
    ∃ T : Stage ν→L[ℂ] Stage ν, ‖T‖≤G/(1-q) ∧
      ∀ x f : Stage ν, HomologicalEq ω ell n B x f ↔ x=T f := by
  let K := (1 : Stage ν→L[ℂ] Stage ν)-M
  have hK : ‖K‖ < 1 := hq.trans_lt hq₁
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one hK
  have hu' : (u:Stage ν→L[ℂ] Stage ν)=M := by
    change (u:Stage ν→L[ℂ] Stage ν)=1-K at hu
    rw [hu]
    dsimp only [K]
    rw [sub_sub_cancel]
  let T := u.inv.comp A
  have hT (f : Stage ν) : M (T f)=A f := by
    have h : M*T=A := by
      rw [←hu',show T=u.inv*A from rfl,←mul_assoc,u.val_inv,one_mul]
    exact congrArg (fun F : Stage ν→L[ℂ] Stage ν => F f) h
  refine ⟨T,?_ ,fun x f => (he x f).trans ?_⟩
  · have hG := (norm_nonneg _).trans hA
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    have hf : T f=A f+K (T f) := by
      have hs : T f-K (T f)=A f := by
        rw [show T f-K (T f)=M (T f) from by simp [K,_root_.sub_apply]]
        exact hT f
      exact sub_eq_iff_eq_add.mp hs
    have hg : ‖T f‖≤G*‖f‖+q*‖T f‖ := by
      conv_lhs => rw [hf]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))))
    rw [show (G/(1-q))*‖f‖=(G*‖f‖)/(1-q) by ring]
    apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
    linarith
  · constructor
    · intro h
      have hEq : M x=M (T f) := h.trans (hT f).symm
      rw [←hu'] at hEq
      exact (ContinuousLinearEquiv.unitsEquiv ℂ (Stage ν) u).injective hEq
    · intro h
      rw [h,hT]

theorem return_shift {ν : PosReal} {ω ell : ℝ} {m n : ℕ}
    {B R : Stage ν→L[ℂ] Stage ν} {G : ℝ}
    (hR : ‖R‖≤G) (hn : |((n:ℝ)-m)*ell| *G<1)
    (he : ∀ x f : Stage ν, HomologicalEq ω ell m B x f ↔ x=R f) :
    ∃ T : Stage ν→L[ℂ] Stage ν,
      ‖T‖≤G/(1-|((n:ℝ)-m)*ell| *G) ∧
      ∀ x f : Stage ν, HomologicalEq ω ell n B x f ↔ x=T f := by
  let d : ℝ := ((n:ℝ)-m)*ell
  let M : Stage ν→L[ℂ] Stage ν := 1+(d:ℂ) • R
  have hNorm : ‖(1:Stage ν→L[ℂ] Stage ν)-M‖≤|d| *G := by
    dsimp only [M]
    rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  apply return_of_small_defect (A:=R) (M:=M) hR hNorm hn
  intro x f
  have hrows :
      HomologicalEq ω ell n B x f ↔ HomologicalEq ω ell m B x (f-(d:ℂ) • x) := by
    unfold HomologicalEq
    have hD (k : ℤ) : denominator ω ell n k=denominator ω ell m k+(d:ℂ) := by
      simp [denominator,d]
      ring
    have hF (i : Fin 3) (k : ℤ) :
       coeff (f-(d:ℂ) • x) i k=coeff f i k-(d:ℂ)*coeff x i k := by
      have hscalar (c : ℂ) (z : Stage ν) :
          coeff (c • z) i k = c * coeff z i k := by
        rw [coeff,PiLp.smul_apply,RadiiPolynomial.lpOneAlg.toRealSeq_smul,Pi.smul_apply,smul_eq_mul]
        rfl
      rw [show coeff (f-(d:ℂ) • x) i k =
          coeff f i k - coeff ((d:ℂ) • x) i k from by
        simp [coeff,PiLp.sub_apply,RadiiPolynomial.lpOneAlg.toRealSeq_sub,Pi.sub_apply]]
      exact congrArg (coeff f i k - ·) (hscalar _ _)
    constructor <;> intro h i k
    · rw [hF]
      have H := h i k
      rw [hD,add_mul] at H
      linear_combination H
    · have H := h i k
      rw [hF] at H
      rw [hD,add_mul]
      linear_combination H
  rw [hrows,he]
  have hMx : M x=x+(d:ℂ) • R x := by
    rw [show M x=(1:Stage ν→L[ℂ] Stage ν) x + ((d:ℂ) • R) x from rfl]
    rfl
  rw [hMx,map_sub,map_smul]
  exact eq_sub_iff_add_eq

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
