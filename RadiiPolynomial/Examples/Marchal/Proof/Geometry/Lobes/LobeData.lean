import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Basic

/-! The exact geometry asserted at the zero-frequency endpoint. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Set

def planarCurve (y z : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (y t, z t)

def reflectHeight (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

noncomputable def firstLobe : Set ℝ := Icc (-(Real.pi / 2)) (Real.pi / 2)

noncomputable def secondLobe : Set ℝ := Icc (Real.pi / 2) (Real.pi / 2 + Real.pi)

/-- The two closed loop images each have one traversal before returning
to the origin. Their intersection is exactly the origin. -/
structure TwoSimpleLobes (y z : ℝ → ℝ) : Prop where
  continuous : Continuous (planarCurve y z)
  initialOrigin : planarCurve y z (-(Real.pi / 2)) = (0, 0)
  middleOrigin : planarCurve y z (Real.pi / 2) = (0, 0)
  finalOrigin : planarCurve y z (Real.pi / 2 + Real.pi) = (0, 0)
  firstSimple : InjOn (planarCurve y z) (Ico (-(Real.pi / 2)) (Real.pi / 2))
  secondSimple : InjOn (planarCurve y z) (Ico (Real.pi / 2) (Real.pi / 2 + Real.pi))
  firstPositive : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < z t
  secondNegative : ∀ t ∈ Ioo (Real.pi / 2) (Real.pi / 2 + Real.pi), z t < 0
  reflected : planarCurve y z '' secondLobe = reflectHeight '' (planarCurve y z '' firstLobe)
  intersection : planarCurve y z '' firstLobe ∩ planarCurve y z '' secondLobe = {(0, 0)}

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
