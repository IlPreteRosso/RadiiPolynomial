import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhysicalDistance

/-! The three-body shift and time reflection pair the two planar
gravitational contributions. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem shifted_difference_reflection_sq (τ s : ℝ) (u : ℝ→ℝ)
    (hs : s*s=1) (hSign : ∀ t, u (-t)=s*u t)
    (hP : Function.Periodic u (3*τ)) (t : ℝ) :
    shiftedDifference τ u (-t)^2=shiftedDifference τ u (t+2*τ)^2 := by
  have h₀ := hP t
  have h₁ := hP (t-τ)
  have hu₁ : u (t+2*τ)=u (t-τ) := by
    convert h₁ using 2
    ring
  have hu₀ : u (t+2*τ+τ)=u t := by
    convert h₀ using 2
    ring
  unfold shiftedDifference
  rw [show -t+τ= -(t-τ) by ring,hSign,hSign,hu₀,hu₁]
  linear_combination (u t-u (t-τ))^2*hs

theorem distance_reflection_shift (a τ : ℝ) (u : Fin 3→ℝ→ℝ)
    (s : Fin 3→ℝ) (hs : ∀ i, s i*s i=1)
    (hSign : ∀ i t, u i (-t)=s i*u i t)
    (hP : ∀ i, Function.Periodic (u i) (3*τ)) (t : ℝ) :
    distanceSquare a τ u (-t)=distanceSquare a τ u (t+2*τ) := by
  unfold distanceSquare
  rw [shifted_difference_reflection_sq τ (s 0) (u 0) (hs 0) (hSign 0) (hP 0) t,
    shifted_difference_reflection_sq τ (s 1) (u 1) (hs 1) (hSign 1) (hP 1) t,
    shifted_difference_reflection_sq τ (s 2) (u 2) (hs 2) (hSign 2) (hP 2) t]

theorem positive_distance_reflection_shift (a τ : ℝ) (u : Fin 3→ℝ→ℝ)
    (w : ℝ→ℝ) (hw : ∀ t, 0<w t)
    (hD : ∀ t, (w t)⁻¹^2=distanceSquare a τ u t)
    (s : Fin 3→ℝ) (hs : ∀ i, s i*s i=1)
    (hSign : ∀ i t, u i (-t)=s i*u i t)
    (hP : ∀ i, Function.Periodic (u i) (3*τ)) (t : ℝ) :
    w (-t)=w (t+2*τ) := by
  have h := distance_reflection_shift a τ u s hs hSign hP t
  rw [←hD,←hD] at h
  have hp₁ := inv_pos.mpr (hw (-t))
  have hp₂ := inv_pos.mpr (hw (t+2*τ))
  apply inv_injective
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((w (-t))⁻¹-(w (t+2*τ))⁻¹)*
      ((w (-t))⁻¹+(w (t+2*τ))⁻¹)=0 by linear_combination h)).resolve_right
  exact (add_pos hp₁ hp₂).ne'

theorem gravity_reflects_to_translate (τ : ℝ) (u w : ℝ→ℝ)
    (hp : Function.Periodic u (3*τ)) (hw : ∀ t, w (-t)=w (t+2*τ)) (t : ℝ) :
    w (-t)^3*shiftedDifference (2*τ) u t =
      -(w (t+2*τ)^3*shiftedDifference τ u (t+2*τ)) := by
  have he : u (t+2*τ+τ)=u t := by
    convert hp t using 2
    ring
  rw [hw,shiftedDifference,shiftedDifference,he]
  ring

end RadiiPolynomial.Examples.Marchal.Internal.Validation
