import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalTail
import RadiiPolynomial.Core.Response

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
  obtain ⟨-, hT, hsolve⟩ := Response.solve (M := M) hA hq hq₁
  exact ⟨M.inverse.comp A, hT, fun x f => (he x f).trans (hsolve x f)⟩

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
