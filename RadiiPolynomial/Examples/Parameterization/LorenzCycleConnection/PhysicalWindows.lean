import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Rational windows for the two physical ends of the finite Lorenz flight.
Side zero is the unstable chart trace; side one is the stable chart trace.
These data and their reader predicate have no shooting-proof imports. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection

def physicalWindowLower : Fin 2 → Fin 3 → ℚ :=
  ![![1340 / 1000, 2351 / 1000, 16156 / 1000],
    ![-2023 / 1000, -3390 / 1000, 15490 / 1000]]

def physicalWindowUpper : Fin 2 → Fin 3 → ℚ :=
  ![![1341 / 1000, 2352 / 1000, 16158 / 1000],
    ![-2022 / 1000, -3389 / 1000, 15491 / 1000]]

/-- Coordinatewise enclosure of a physical chart trace. -/
def InPhysicalWindow (side : Fin 2) (x : Fin 3 → ℝ) : Prop :=
  ∀ i, (physicalWindowLower side i : ℝ) ≤ x i ∧
    x i ≤ (physicalWindowUpper side i : ℝ)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection
