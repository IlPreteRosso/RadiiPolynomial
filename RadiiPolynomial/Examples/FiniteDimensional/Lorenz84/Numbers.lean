import RadiiPolynomial.Certification.FinitePolynomial.Validate

/-!
# A branch of equilibria of the Lorenz-84 model: data

J.-P. Lessard, *Delay differential equations and continuation* (lecture notes), Section 2.4. The
equilibria of the Lorenz-84 model with `α = 1/4`, `β = 4`, `γ = 1/2` are the zeros of `F l`,
equation (18); the parameter `l` is the `λ` of the notes. The notes give four parameter values with
approximate equilibria, and in the caption of Figure 14 a radius for each of the three segments
between consecutive values.

* The claim: `F`, `node`, `xbar`, `rad` are the equation and the printed numbers, and `centre` is
  the point of the polygon over the parameter `l`. The norm on `Fin 3 → ℝ` is the maximum norm.
* The proof: `field` is the part of the equation without the parameter, as polynomial syntax.
  `frame k` is one fixed ball with a return matrix for the segment `k`; the ball contains the tube
  of that segment. Its centre is close to the middle of the segment and its matrix to the inverse of
  the Jacobian matrix there. `Ycap` and `Zcap` are the two bounds that `Certificate` proves. These
  numbers are not in the notes.
-/

open MvPolyBridge RadiiPolynomial.Certification.FinitePolynomial

namespace RadiiPolynomial.Examples.FiniteDimensional.Lorenz84

/-! ## The claim -/

/-- The right-hand side of equation (18). -/
noncomputable def F (l : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(x 0) / 4 - x 1 ^ 2 - x 2 ^ 2 + l / 4,
    -(x 1) + x 0 * x 1 - 4 * x 0 * x 2 + 1 / 2,
    -(x 2) + 4 * x 0 * x 1 + x 0 * x 2]

/-- The four parameter values. -/
noncomputable def node : Fin 4 → ℝ := ![0.8, 0.85, 0.89, 0.925]

/-- The approximate equilibria at the four parameter values. -/
noncomputable def xbar : Fin 4 → Fin 3 → ℝ :=
  ![![-0.056551859183890, 0.452495729654079, -0.096879200248534],
    ![-0.043505480122129, 0.466188932513298, -0.077744769808933],
    ![-0.032746172312211, 0.476481288735590, -0.060432810317938],
    ![-0.022963874112357, 0.484866398590268, -0.043537846136356]]

/-- The radii of the three segments. -/
noncomputable def rad : Fin 3 → ℝ := ![7e-3, 4.2e-3, 3.9e-3]

/-- The point of the segment from `xbar k` to `xbar (k + 1)` over the parameter `l`. -/
noncomputable def centre (k : Fin 3) (l : ℝ) : Fin 3 → ℝ :=
  AffineMap.lineMap (xbar k.castSucc) (xbar k.succ)
    ((l - node k.castSucc) / (node k.succ - node k.castSucc))

/-! ## The proof -/

/-- `(-x₀/4 - x₁² - x₂², -x₁ + x₀x₁ - 4x₀x₂ + 1/2, -x₂ + 4x₀x₁ + x₀x₂)`. -/
def field : Fin 3 → CompPoly 3 := ![
  .sub (.sub (.smul (-1/4) (.X 0)) (.mul (.X 1) (.X 1))) (.mul (.X 2) (.X 2)),
  .add (.sub (.sub (.mul (.X 0) (.X 1)) (.X 1)) (.smul 4 (.mul (.X 0) (.X 2)))) (.C (1/2)),
  .add (.sub (.smul 4 (.mul (.X 0) (.X 1))) (.X 2)) (.mul (.X 0) (.X 2))]

/-- One fixed ball for each segment, with an approximate inverse of the derivative. -/
def frame (k : Fin 3) : Validation 3 where
  center := ![![-0.05, 0.459, -0.087], ![-0.038, 0.471, -0.069], ![-0.028, 0.481, -0.052]] k
  inverse := ![!![-1.05, 0.91, 0; -1.1, 0.04, -0.17; -1.53, 1.51, -0.92],
    !![-1.08, 0.98, 0; -1.03, -0.01, -0.14; -1.73, 1.71, -0.94],
    !![-1.12, 1.04, 0; -0.96, -0.07, -0.1; -1.93, 1.91, -0.96]] k
  radius := ![0.017, 0.013, 0.0125] k
  radius_pos := by revert k; decide +kernel

/-- The bound of the returned residual along the polygon. -/
def Ycap : ℚ := 4e-4

/-- The bound of the derivative defect on the three balls. -/
def Zcap : ℚ := 0.55

end RadiiPolynomial.Examples.FiniteDimensional.Lorenz84
