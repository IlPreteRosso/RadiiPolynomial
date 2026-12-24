import Mathlib

/-!
# A branch of equilibria of the Lorenz-84 model

J.-P. Lessard, *Delay differential equations and continuation* (lecture notes), Section 2.4:
equation (18) with `α = 1/4`, `β = 4`, `γ = 1/2`, four parameter values with approximate equilibria,
and the radii of the three segments from the caption of Figure 14. The decimals are exact. The
parameter `l` is the `λ` of the notes, and the norm on `Fin 3 → ℝ` is the maximum norm.
-/

noncomputable section

namespace LessardLorenz84

/-- The right-hand side of equation (18). -/
def F (l : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(x 0) / 4 - x 1 ^ 2 - x 2 ^ 2 + l / 4,
    -(x 1) + x 0 * x 1 - 4 * x 0 * x 2 + 1 / 2,
    -(x 2) + 4 * x 0 * x 1 + x 0 * x 2]

/-- The four parameter values. -/
def node : Fin 4 → ℝ := ![0.8, 0.85, 0.89, 0.925]

/-- The approximate equilibria at the four parameter values. -/
def xbar : Fin 4 → Fin 3 → ℝ :=
  ![![-0.056551859183890, 0.452495729654079, -0.096879200248534],
    ![-0.043505480122129, 0.466188932513298, -0.077744769808933],
    ![-0.032746172312211, 0.476481288735590, -0.060432810317938],
    ![-0.022963874112357, 0.484866398590268, -0.043537846136356]]

/-- The radii of the three segments. -/
def rad : Fin 3 → ℝ := ![7e-3, 4.2e-3, 3.9e-3]

/-- The point of the segment from `xbar k` to `xbar (k + 1)` over the parameter `l`. -/
def centre (k : Fin 3) (l : ℝ) : Fin 3 → ℝ :=
  AffineMap.lineMap (xbar k.castSucc) (xbar k.succ)
    ((l - node k.castSucc) / (node k.succ - node k.castSucc))

end LessardLorenz84
