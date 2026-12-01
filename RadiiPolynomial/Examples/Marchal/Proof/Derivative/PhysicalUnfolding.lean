import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue

/-! The distance unfolding parameter is determined by a positive
periodic distance variable. This formulation consumes the first-order
equation and the anchor of the realized trajectory. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem remove_distance_unfolding
    (w D dw dD : ℝ → ℝ) (P α : ℝ) (hP : 0<P)
    (hW : ∀ t, HasDerivAt w (dw t) t) (hD : ∀ t, HasDerivAt D (dD t) t)
    (hw : ∀ t, 0<w t)
    (hODE : ∀ t, dw t = -(w t)^3*dD t/2-α)
    (hwP : w 0=w P) (hDP : D 0=D P) (hAnchor : (w 0)⁻¹^2=D 0) :
    α=0 ∧ ∀ t, (w t)⁻¹^2=D t := by
  let F : ℝ→ℝ := fun t => (w t)⁻¹^2-D t
  have hF (t : ℝ) : HasDerivAt F (2*α*(w t)⁻¹^3) t := by
    have hn : w t≠0 := (hw t).ne'
    have h := (((hW t).inv hn).pow 2).sub (hD t)
    convert h using 1
    rw [show (w⁻¹) t=(w t)⁻¹ by rfl,show 2-1=(1:ℕ) by decide,pow_one,hODE]
    field_simp [hn]
    ring
  have hCont : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have hEnd : F 0=F P := by simp [F,hwP,hDP]
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_zero hP hCont.continuousOn hEnd (fun s _ => hF s)
  have hα : α=0 := by
    have hn : (w t)⁻¹^3≠0 := pow_ne_zero _ (inv_ne_zero (hw t).ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hn)).resolve_left (by norm_num)
  have hF' (t : ℝ) : deriv F t=0 := by
    rw [(hF t).deriv,hα,mul_zero,zero_mul]
  refine ⟨hα,fun t => sub_eq_zero.mp ?_⟩
  change F t=0
  exact (is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) hF' t 0).trans
    (sub_eq_zero.mpr hAnchor)

end RadiiPolynomial.Examples.Marchal.Internal.Validation
