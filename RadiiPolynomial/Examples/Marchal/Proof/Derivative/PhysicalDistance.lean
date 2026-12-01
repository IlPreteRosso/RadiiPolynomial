import RadiiPolynomial.Examples.Marchal.Proof.Family.Physical
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhysicalUnfolding
import Mathlib.Algebra.Ring.Periodic

/-! Read the scalar distance derivative from the kinematic equations
and eliminate the distance unfolding constant. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem shiftedDifference_hasDerivAt (τ : ℝ) (u v : ℝ→ℝ)
    (h : ∀ t, HasDerivAt u (v t) t) (t : ℝ) :
    HasDerivAt (shiftedDifference τ u) (shiftedDifference τ v t) t := by
  have hShift : HasDerivAt (fun s => u (s+τ)) (v (t+τ)) t := by
    simpa only [mul_one,Function.comp_def,id_eq] using
      (h (t+τ)).comp t ((hasDerivAt_id t).add_const τ)
  exact (h t).sub hShift

theorem distanceSquare_hasDerivAt (a τ : ℝ) (u v : Fin 3→ℝ→ℝ)
    (hKin : ∀ i t, HasDerivAt (u i) (v i t) t) (t : ℝ) :
    HasDerivAt (distanceSquare a τ u) (2*distanceVelocity a τ u v t) t := by
  have d (i : Fin 3) := (shiftedDifference_hasDerivAt τ (u i) (v i) (hKin i) t).pow 2
  have h := ((d 0).add (d 1)).add ((d 2).const_mul a)
  convert h using 1
  · funext s
    rfl
  · unfold distanceVelocity
    norm_num
    ring

theorem distance_return_of_kinematics
    (a τ P α : ℝ) (hP : 0<P) (u v : Fin 3→ℝ→ℝ) (w : ℝ→ℝ)
    (hKin : ∀ i t, HasDerivAt (u i) (v i t) t)
    (hW : ∀ t, HasDerivAt w (-α-(w t)^3*distanceVelocity a τ u v t) t)
    (hpos : ∀ t, 0<w t) (hUP : ∀ i, Function.Periodic (u i) P)
    (hWP : Function.Periodic w P) (hAnchor : (w 0)^2*distanceSquare a τ u 0=1) :
    α=0 ∧ ∀ t, (w t)⁻¹^2=distanceSquare a τ u t := by
  have hwP : w 0=w P := by simpa using (hWP 0).symm
  have hdP : distanceSquare a τ u 0=distanceSquare a τ u P := by
    have h0 (i : Fin 3) : u i P=u i 0 := by simpa using hUP i 0
    have hτ (i : Fin 3) : u i (P+τ)=u i τ := by simpa only [add_comm] using hUP i τ
    simp [distanceSquare,shiftedDifference,h0,hτ]
  have hAn : (w 0)⁻¹^2=distanceSquare a τ u 0 := by
    rw [inv_pow]
    apply (mul_left_cancel₀ (pow_ne_zero 2 (hpos 0).ne'))
    rw [mul_inv_cancel₀ (pow_ne_zero 2 (hpos 0).ne'),hAnchor]
  apply remove_distance_unfolding w (distanceSquare a τ u)
    (fun t => -α-(w t)^3*distanceVelocity a τ u v t)
    (fun t => 2*distanceVelocity a τ u v t)
    P α hP hW (distanceSquare_hasDerivAt a τ u v hKin) hpos _ hwP hdP hAn
  intro t
  ring

end RadiiPolynomial.Examples.Marchal.Internal.Validation
