import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import Mathlib.Algebra.Ring.Periodic

/-! The real periodic rotating equation of the endpoint. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal

noncomputable section

def shiftedDifference (τ : ℝ) (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  f t-f (t+τ)

def distanceSquare (a τ : ℝ) (u : Fin 3 → ℝ→ℝ) (t : ℝ) : ℝ :=
  shiftedDifference τ (u 0) t ^ 2 + shiftedDifference τ (u 1) t ^ 2 +
    a*shiftedDifference τ (u 2) t ^ 2

def distanceVelocity (a τ : ℝ) (u v : Fin 3 → ℝ→ℝ) (t : ℝ) : ℝ :=
  shiftedDifference τ (u 0) t*shiftedDifference τ (v 0) t +
    shiftedDifference τ (u 1) t*shiftedDifference τ (v 1) t +
    a*shiftedDifference τ (u 2) t*shiftedDifference τ (v 2) t


def frequency (θ : ℝ) : ℝ := (1-Real.cos θ)/2


/-- A periodic rotating-coordinate fibre with vertical metric coefficient
`a` and prescribed initial vertical coordinate `z₀`. -/
structure RotatingFibre (ω a z₀ : ℝ) (u v : Fin 3→ℝ→ℝ) (w : ℝ→ℝ) : Prop where
  positionPeriodic : ∀ i, Function.Periodic (u i) (2*Real.pi)
  velocityPeriodic : ∀ i, Function.Periodic (v i) (2*Real.pi)
  distancePeriodic : Function.Periodic w (2*Real.pi)
  distancePositive : ∀ t, (9/50:ℝ)<w t
  distanceIdentity : ∀ t, (w t)⁻¹^2=distanceSquare a angle u t
  verticalAnchor : u 2 0=z₀
  kinematics : ∀ i t, HasDerivAt (u i) (v i t) t
  accelerationOne : ∀ t, HasDerivAt (v 0)
    (ω^2*u 0 t-2*ω*v 1 t-w t^3*shiftedDifference angle (u 0) t+
      w (t+2*angle)^3*shiftedDifference angle (u 0) (t+2*angle)) t
  accelerationTwo : ∀ t, HasDerivAt (v 1)
    (ω^2*u 1 t+2*ω*v 0 t-w t^3*shiftedDifference angle (u 1) t+
      w (t+2*angle)^3*shiftedDifference angle (u 1) (t+2*angle)) t
  accelerationThree : ∀ t, HasDerivAt (v 2)
    (-w t^3*shiftedDifference angle (u 2) t+
      w (t+2*angle)^3*shiftedDifference angle (u 2) (t+2*angle)) t


abbrev ScaledRotatingFibre (ω a : ℝ) (u v : Fin 3→ℝ→ℝ) (w : ℝ→ℝ) :=
  RotatingFibre ω a 1 u v w

def scaleVertical (c : ℝ) (u : Fin 3→ℝ→ℝ) (i : Fin 3) : ℝ→ℝ :=
  if i=2 then fun t => c*u i t else u i

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
