import Mathlib

/-!
# A renormalization operator for Lorenz maps: the statement

Björn Winckler, *A renormalization fixed point for Lorenz maps*, arXiv:0908.0723v2 (14 March 2010).
The operator is on page 10 (Section 5.1), the coordinates and the norm on page 10 (Section 5.2,
Definitions 5.1 and 5.2), and the critical exponent 2 on page 5. The twenty decimals, the bound
`1/10000` and the condition `0 < lam < 1` are not in the paper.

The two functional identities are stated, and nothing else of Theorem 2.11 of the paper.
-/

noncomputable section

namespace WincklerLorenz

/-- The radius `s` of the disk of `phi` about 1 (page 10). -/
def s : ℚ := 11 / 5

/-- The radius `t` of the disk of `psi` about 0 (page 10). -/
def t : ℚ := 1 / 2

/-- Ten numbers chosen by this example for the coefficients of `phi`. -/
def aHead : Fin 10 → ℚ :=
  ![-0.75194431, -2.53490312, 0.29815187, 0.09032853, -0.00723983,
    -0.00088389, 0.00010631, -0.00000041, -0.00000108, 0.00000008]

/-- Ten numbers chosen by this example for the coefficients of the series in `psi`. -/
def bHead : Fin 10 → ℚ :=
  ![6.24308909, -2.12610125, 0.16458248, 0.05256530, -0.01852247,
    0.00323696, -0.00028315, -0.00003266, 0.00001773, -0.00000331]

/-- The sequence `aHead` continued by zero (chosen by this example). -/
def a0 (k : ℕ) : ℚ := if h : k < 10 then aHead ⟨k, h⟩ else 0

/-- The sequence `bHead` continued by zero (chosen by this example). -/
def b0 (k : ℕ) : ℚ := if h : k < 10 then bHead ⟨k, h⟩ else 0

/-- The bound for the distance to `(a0, b0)` (chosen by this example). -/
def err : ℚ := 1 / 10000

/-- The function `phi` with coefficients `a` (page 10), at a real point. -/
def phi (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, a k * ((z - 1) / (s : ℝ)) ^ k

/-- The function `psi` with coefficients `b` (page 10), at a real point. -/
def psi (b : ℕ → ℝ) (z : ℝ) : ℝ := -1 + z * ∑' k : ℕ, b k * (z / (t : ℝ)) ^ k

/-- The branch `f(x) = phi(x^2)` (page 10); the exponent 2 is printed on page 5. -/
def f (a : ℕ → ℝ) (x : ℝ) : ℝ := phi a (x ^ 2)

/-- The branch `g(x) = psi(x^2)` (page 10); the exponent 2 is printed on page 5. -/
def g (b : ℕ → ℝ) (x : ℝ) : ℝ := psi b (x ^ 2)

/-- `f` may be evaluated at `x`: the point `x^2` is in the closed disk of `phi` (page 10). -/
def InDomF (x : ℝ) : Prop := |x ^ 2 - 1| ≤ (s : ℝ)

/-- `g` may be evaluated at `x`: the point `x^2` is in the closed disk of `psi` (page 10). -/
def InDomG (x : ℝ) : Prop := |x ^ 2| ≤ (t : ℝ)

/-- `lam = -f(f(-1))` (page 10), with both evaluations of `f` defined. -/
def IsScale (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  InDomF (-1) ∧ InDomF (f a (-1)) ∧ lam = -f a (f a (-1))

/-- The first component of the fixed point equation (page 10) on the interval [-1, 0] (page 9), with
every evaluation of `f` and `g` defined. -/
def FixedLeft (lam : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 0,
    InDomF x ∧ InDomF (lam * x) ∧ InDomG (f a (lam * x)) ∧
      lam * f a x = g b (f a (lam * x))

/-- The second component of the fixed point equation (page 10) on the interval [0, r] with
`r = f(0)` (page 9), with every evaluation of `f` and `g` defined. -/
def FixedRight (lam : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) (f a 0),
    InDomG x ∧ InDomG (lam * x) ∧ InDomF (g b (lam * x)) ∧ InDomF (f a (g b (lam * x))) ∧
      lam * g b x = f a (f a (g b (lam * x)))

end WincklerLorenz
