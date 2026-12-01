import RadiiPolynomial.Examples.Marchal.Proof.Family.Physical
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Lobes.LobeData

/-! Physical normalization and the figure-eight predicate at frequency zero. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation
noncomputable section

def verticalScale (x:ClosedState) (θ:ℝ) := Real.sqrt (amplitude x θ)
def position (x:ClosedState) (θ:ℝ) := scaleVertical (verticalScale x θ) (readU x θ)
def velocity (x:ClosedState) (θ:ℝ) := scaleVertical (verticalScale x θ) (readV x θ)

/-- Both lobes belong to the physical orbit in the yz-plane. Their shared
origin is a transverse self-intersection. -/
structure FigureEightEndpoint (x:ClosedState) : Prop where
  planar : ∀ t,position x 0 0 t=0 ∧ velocity x 0 0 t=0
  lobes : TwoSimpleLobes (position x 0 1) (position x 0 2)
  transverse : velocity x 0 1 (Real.pi/2)*velocity x 0 2 (-(Real.pi/2)) -
    velocity x 0 2 (Real.pi/2)*velocity x 0 1 (-(Real.pi/2)) ≠ 0

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
