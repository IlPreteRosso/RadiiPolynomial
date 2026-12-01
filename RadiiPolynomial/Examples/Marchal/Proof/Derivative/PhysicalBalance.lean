import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The first planar mean equation determines the balance unfolding
constant once gravity has the required translate pairing. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open MeasureTheory intervalIntegral

theorem balance_return_of_periodic_integrals
    (P η β ω : ℝ) (hP : 0<P)
    (u v V U g : ℝ→ℝ)
    (hu : Continuous u) (hV : Continuous V) (hg : Continuous g)
    (hU : ∀ t, HasDerivAt U (V t) t) (hUP : Function.Periodic U P)
    (hvP : Function.Periodic v P) (hgP : Function.Periodic g P)
    (hMean : (∫ t in 0..P,u t)=0)
    (hVeq : ∀ t, HasDerivAt v (-β+ω^2*u t-2*ω*V t-g t+g (t+η)) t) :
    β=0 := by
  let C : ℝ→ℝ := fun _ => -β
  let X : ℝ→ℝ := fun t => ω^2*u t
  let Y : ℝ→ℝ := fun t => 2*ω*V t
  let G : ℝ→ℝ := fun t => g (t+η)
  have hC : IntervalIntegrable C volume 0 P := continuous_const.intervalIntegrable 0 P
  have hX : IntervalIntegrable X volume 0 P := (hu.const_mul _).intervalIntegrable 0 P
  have hY : IntervalIntegrable Y volume 0 P := (hV.const_mul _).intervalIntegrable 0 P
  have hG : IntervalIntegrable G volume 0 P :=
    (hg.comp (continuous_id.add continuous_const)).intervalIntegrable 0 P
  have hG0 : IntervalIntegrable g volume 0 P := hg.intervalIntegrable 0 P
  have hInt : (∫ t in 0..P, C t+X t-Y t-g t+G t)=0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hVeq t)
      (((hC.add hX).sub hY).sub hG0 |>.add hG)]
    have hp : v P=v 0 := by simpa only [zero_add] using hvP 0
    rw [hp,sub_self]
  have hY0 : (∫ t in 0..P, V t)=0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hU t) (hV.intervalIntegrable 0 P)]
    have hp : U P=U 0 := by simpa only [zero_add] using hUP 0
    rw [hp,sub_self]
  have hPair : (∫ t in 0..P, G t)=∫ t in 0..P,g t := by
    change (∫ t in 0..P,g (t+η))=_
    rw [integral_comp_add_right]
    simpa only [zero_add,add_comm P η] using hgP.intervalIntegral_add_eq η 0
  rw [integral_add (((hC.add hX).sub hY).sub hG0) hG,
    integral_sub ((hC.add hX).sub hY) hG0,
    integral_sub (hC.add hX) hY,integral_add hC hX,hPair,sub_add_cancel] at hInt
  unfold C X Y at hInt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hMean,hY0,mul_zero,mul_zero,add_zero,sub_zero] at hInt
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_neg,neg_eq_zero] at hInt
  exact (mul_eq_zero.mp hInt).resolve_left hP.ne'

end RadiiPolynomial.Examples.Marchal.Internal.Validation
