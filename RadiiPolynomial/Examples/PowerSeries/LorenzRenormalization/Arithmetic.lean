import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Floor

/-!
# A renormalization operator for Lorenz maps: finite arithmetic

Rational polynomials with an error radius (`Ball`), and expressions `E` in two unknown power series
built by ring operations and by the substitution `app i a` of an expression into the `i`-th series.
`encl` encloses the value of an expression, `ok` checks that every argument of a substitution has
norm below one, and `dencl` encloses the secant operator of an expression on one direction. The two
equations are the expressions `eR 0`, `eR 1` with the scale `eL`. Everything here is computable.
-/

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

/-- Coefficient list in ascending degree plus an error radius. -/
structure Ball where
  /-- The coefficients, in ascending degree. -/
  p : List ℚ
  /-- The error radius. -/
  e : ℚ

/-- The sum of two coefficient lists. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- A rational multiple of a coefficient list. -/
def psmul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

/-- The product of two coefficient lists. -/
def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- The sum of the absolute values. -/
def l1 : List ℚ → ℚ
  | [] => 0
  | a :: p => |a| + l1 p

/-- The denominator of the rounded coefficients. -/
def bits : ℕ := 2 ^ 64

/-- Rounding down to the denominator `bits`. -/
def rnd (c : ℚ) : ℚ := mkRat ⌊c * bits⌋ bits

/-- An upper bound with the denominator `bits`, up to the maximum. -/
def up (e : ℚ) : ℚ := max e (rnd e + 1 / bits)

/-- The number of coefficients kept after a product. -/
def deg : ℕ := 30

/-- Truncation and rounding; the error radius takes the difference. -/
def clean (B : Ball) : Ball :=
  let q := (B.p.take deg).map rnd
  ⟨q, up (B.e + l1 (padd B.p (psmul (-1) q)))⟩

/-- A bound for the norm of the elements of the ball. -/
def mag (B : Ball) : ℚ := l1 B.p + B.e

/-- The sum of two balls. -/
def badd (B C : Ball) : Ball := ⟨padd B.p C.p, B.e + C.e⟩

/-- A rational multiple of a ball. -/
def bsmul (c : ℚ) (B : Ball) : Ball := ⟨psmul c B.p, |c| * B.e⟩

/-- The product of two balls, rounded. -/
def bmul (B C : Ball) : Ball := clean ⟨pmul B.p C.p, mag B * C.e + B.e * l1 C.p⟩

/-- The powers of a ball. -/
def bpow (U : Ball) : ℕ → Ball
  | 0 => ⟨[1], 0⟩
  | k + 1 => bmul U (bpow U k)

/-- Values at `U` of the polynomial `l` and of its divided difference. -/
def horner : List ℚ → Ball → Ball × Ball
  | [], _ => (⟨[], 0⟩, ⟨[], 0⟩)
  | c :: l, U =>
    let h := horner l U
    (badd ⟨[c], 0⟩ (bmul U h.1), badd h.1 (bmul U h.2))

/-- Expressions in two unknown series; `app i a` is the `i`-th series at the argument `a`. -/
inductive E
  | con (q : ℚ)
  | X
  | add (a b : E)
  | smul (q : ℚ) (a : E)
  | mul (a b : E)
  | sq (a : E)
  | app (i : Fin 2) (a : E)

section
variable (c : Fin 2 → List ℚ) (r : ℚ)

/-- The enclosure of the value of an expression, for series within `r` of the polynomials `c`. -/
def encl : E → Ball
  | .con q => ⟨[q], 0⟩
  | .X => ⟨[0, 1], 0⟩
  | .add a b => badd (encl a) (encl b)
  | .smul q a => bsmul q (encl a)
  | .mul a b => bmul (encl a) (encl b)
  | .sq a => let A := encl a; bmul A A
  | .app i a => badd (horner (c i) (encl a)).1 ⟨[], r⟩

/-- Every argument of a substitution has norm below one. -/
def ok : E → Bool
  | .con _ => true
  | .X => true
  | .add a b => ok a && ok b
  | .smul _ a => ok a
  | .mul a b => ok a && ok b
  | .sq a => ok a
  | .app _ a => ok a && decide (mag (encl c r a) < 1)

/-- Enclosure of the secant operator on one direction; `col i U` encloses the substitution of `U`
in the `i`-th component of the direction. -/
def dencl (col : Fin 2 → Ball → Ball) : E → Ball
  | .con _ => ⟨[], 0⟩
  | .X => ⟨[], 0⟩
  | .add a b => badd (dencl col a) (dencl col b)
  | .smul q a => bsmul q (dencl col a)
  | .mul a b => badd (bmul (dencl col a) (encl c r b)) (bmul (encl c r a) (dencl col b))
  | .sq a => bmul (dencl col a) (bsmul 2 (encl c r a))
  | .app i a =>
    let U := encl c r a
    badd (col i U) (bmul (badd (horner (c i) U).2 ⟨[], r / (1 - mag U)⟩) (dencl col a))
end

/-- Direction `e_k` in component `i₀`. -/
def colFin (i₀ : Fin 2) (k : ℕ) (i : Fin 2) (U : Ball) : Ball :=
  if i = i₀ then bpow U k else ⟨[], 0⟩

/-- Any direction `e_k`, `m ≤ k`, in component `i₀`. -/
def colInf (i₀ : Fin 2) (m : ℕ) (i : Fin 2) (U : Ball) : Ball :=
  if i = i₀ then ⟨[], mag U ^ m⟩ else ⟨[], 0⟩

/-! The two equations, in the unit-disk coordinates of page 10. -/

/-- The number `1 / s`. -/
def sInv : ℚ := 5 / 11

/-- The number `t`. -/
def tR : ℚ := 1 / 2

/-- `λ = -f([f(0)² - 1]/s)`. -/
def eL : E := .smul (-1) (.app 0 (.smul sInv (.add (.sq (.app 0 (.con 0))) (.con (-1)))))

/-- The coordinate of `(λ x)²` in the disk of `phi`. -/
def ePf : E := .add (.mul (.sq eL) (.add .X (.con sInv))) (.con (-sInv))

/-- `f(λ x)²`. -/
def eF2 : E := .sq (.app 0 ePf)

/-- The coordinate of `f(λ x)²` in the disk of `psi`. -/
def eF3 : E := .smul 2 eF2

/-- `g(f(λ x))`; the first equation is `λ f = eR 0`. -/
def eR1 : E := .add (.con (-1)) (.mul eF2 (.app 1 eF3))

/-- The coordinate of `(λ x)²` in the disk of `psi`. -/
def ePg : E := .mul (.sq eL) .X

/-- `g(λ x)`. -/
def ePsi : E := .add (.con (-1)) (.smul tR (.mul ePg (.app 1 ePg)))

/-- The coordinate of `g(λ x)²` in the disk of `phi`. -/
def eG3 : E := .smul sInv (.add (.sq ePsi) (.con (-1)))

/-- The coordinate of `f(g(λ x))²` in the disk of `phi`. -/
def eG5 : E := .smul sInv (.add (.sq (.app 0 eG3)) (.con (-1)))

/-- `f(f(g(λ x)))`; `λ g` is twice the shift of it, by the factor `z` in `psi`. -/
def eR2 : E := .app 0 eG5

/-- The right sides of the two equations. -/
def eR (i : Fin 2) : E := if i = 0 then eR1 else eR2

/-- Identity on the first component, twice the backward shift on the second. -/
def shB (i : Fin 2) (B : Ball) : Ball := if i = 0 then B else bsmul 2 ⟨B.p.tail, B.e⟩

section
variable (c : Fin 2 → List ℚ) (r lam0 : ℚ)

/-- Residual of component `i`. -/
def resB (i : Fin 2) : Ball :=
  badd (bmul (encl c r eL) ⟨c i, r⟩) (bsmul (-1) (shB i (encl c r (eR i))))

/-- Remainder `T e - λ₀ e` of a column, component `i`, for a direction in component `i₀`. -/
def remB (i₀ : Fin 2) (col : Fin 2 → Ball → Ball) (i : Fin 2) : Ball :=
  badd (badd (bmul (dencl c r col eL) ⟨c i, r⟩)
      ⟨[], if i = i₀ then mag (badd (encl c r eL) ⟨[-lam0], 0⟩) else 0⟩)
    (bsmul (-1) (shB i (dencl c r col (eR i))))
end

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
