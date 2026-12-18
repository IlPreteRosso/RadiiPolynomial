import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core
import RadiiPolynomial.Analysis.Norm.FiniteSum

/-!
# Norm and Lipschitz bounds computed from polynomial syntax

`normBound p R` bounds `‖p.evalBanach a‖` when `‖a i‖ ≤ R i`, and `lipschitzBound p R`
is a Lipschitz constant of `a ↦ p.evalBanach a` on that ball with respect to the sup norm
`‖a - b‖` of `Fin L → A`. Both are structural recursions over the syntax tree, valued in
any division ring (`ℚ` for exact certificates, `ℝ` for analytic statements;
`normBound_ratCast` connects the two, `normBoundK_ratCast` and `lipschitzBoundK_ratCast` for the
recursions with a product constant), and hold in any normed commutative real algebra
whose unit has norm one. No calculus is used; the multiplication case is
`x y - x' y' = (x - x') y' + x (y - y')`.

The bounds are triangle-inequality bounds: they cannot see cancellation inside the
evaluated polynomial, so a certificate that bounds the evaluated element itself in exact
arithmetic (`finsum_bound` on its coefficient array) can be sharper. They are exact for
the constants a radii-polynomial certificate usually states (Example 14.2.1's `K`, `Z₂`
factor and vector-field Lipschitz constant are all equal to the syntactic values).

The vector-field consequence `lipschitzOnWith_evalBanach_pi` gives an explicit Lipschitz
constant on a closed ball of `Fin L → ℝ`, replacing compactness arguments that only produce
an existential constant.

`anchoredBound c ρ p` bounds the difference anchored at a rational centre `c`,
`‖p(c + u) - p(c)‖ ≤ anchoredBound c ρ p · ‖u‖` for `‖u‖ ≤ ρ` (`norm_evalBanach_add_sub_le`,
`norm_evalBanach_sub_center_le`), with the centre values computed exactly by `evalQ`.

`derivativeCentredBound p β δ` is the centred value bound of `norm_evalBanach_sub_le_centred` summed
over the formal partials of `p`: the majorant of the derivative difference on the centred ball
`‖b i‖ ≤ β i`, `‖a i - b i‖ ≤ δ i` (the derivative bound itself is
`RadiiPolynomial.Galerkin.norm_gradCLM_sub_le_centred`).

## A unit of any norm

In an algebra with `‖1‖ ≤ u` the same estimates hold for the procedures `normBoundU u`,
`lipschitzBoundU u` and `anchoredBoundU c ρ u` (the theorems `…_of_norm_one_le`). An
embedded rational constant `r` is the element `r · 1`, of norm `|r| ‖1‖ ≤ |r| u`, so the constant
clause of a value bound reads `|r| · u`; a rational acting as a scalar (`smul`) and the coefficient
`1` of an increment (the variable clause of a Lipschitz or anchored bound) keep the factor `|r|`,
resp. `1`. The readings through the formal partials (`derivativeBound`,
`derivativeLipschitzBound`, `derivativeCentredBound`) are provided for a unit of norm one only: at
a general unit they would pay the norm `u` of every constant `1 = ∂X` the differentiation creates,
which the directional recursion `lipschitzBoundU u` does not. At `u = 1` each procedure is the one
above (`normBoundU_one` and its siblings), and the estimates for a unit of norm one are the
corollaries.

A product constant `κ` (`φ (x y) ≤ κ φ x φ y` for a norm `φ`) is carried by scaling: the ring norm
`κ φ` is submultiplicative, `normBoundK κ u` and `lipschitzBoundK κ u` are the recursions with
product clauses `κ N_p N_q` and `κ (L_p N_q + N_p L_q)`, and
`κ * p.normBoundK κ u R = p.normBoundU (κ * u) (κ • R)` (`normBoundK_scale`),
`p.lipschitzBoundK κ u R = p.lipschitzBoundU (κ * u) (κ • R)` (`lipschitzBoundK_scale`): a premise
stated in `φ` at the radii `R` is the premise of the ring estimates at the radii `κ • R`.
-/

namespace MvPolyBridge.CompPoly

variable {L : ℕ}

section Defs

variable {K : Type*} [DivisionRing K]

/-- A bound on `‖p.evalBanach a‖` from bounds `R i ≥ ‖a i‖` on the inputs. -/
@[simp] def normBound : CompPoly L → (Fin L → K) → K
  | .C r, _ => ((|r| : ℚ) : K)
  | .X i, R => R i
  | .add p q, R => p.normBound R + q.normBound R
  | .sub p q, R => p.normBound R + q.normBound R
  | .mul p q, R => p.normBound R * q.normBound R
  | .neg p, R => p.normBound R
  | .smul r p, R => ((|r| : ℚ) : K) * p.normBound R

/-- A Lipschitz constant of `a ↦ p.evalBanach a` on the ball `‖a i‖ ≤ R i`, with respect to
the sup norm `‖a - b‖`. -/
@[simp] def lipschitzBound : CompPoly L → (Fin L → K) → K
  | .C _, _ => 0
  | .X _, _ => 1
  | .add p q, R => p.lipschitzBound R + q.lipschitzBound R
  | .sub p q, R => p.lipschitzBound R + q.lipschitzBound R
  | .mul p q, R => p.lipschitzBound R * q.normBound R + p.normBound R * q.lipschitzBound R
  | .neg p, R => p.lipschitzBound R
  | .smul r p, R => ((|r| : ℚ) : K) * p.lipschitzBound R

/-- Operator-norm constant of the derivative of `a ↦ p.evalBanach a` on the ball
`‖a i‖ ≤ R i`, for a geometry whose inputs enter unsymmetrized (Taylor): the sum of the
syntactic bounds of the formal partials. The Chebyshev constant is twice this
(`CompPoly.Chebyshev.derivativeBound_eq_two_mul`). The direction bound in sum form is
`norm_sum_pderiv_mul_le` below; on `l1Weighted` the partial-derivative sum is bounded by
`CompPoly.sum_norm_aeval_pderiv_le` (`CompPoly/WeightedL1.lean`). -/
def derivativeBound (p : CompPoly L) (R : Fin L → K) : K :=
  ∑ i, (p.pderiv i).normBound R

/-- Lipschitz constant of `a ↦ fderiv (evalBanach p) a` on the same ball, same geometry:
the sum of the syntactic Lipschitz constants of the formal partials. This file only defines
the constant; the Lipschitz statement is `CompPoly.norm_fderiv_evalBanach_sub_le` (on
`l1Weighted`, in `CompPoly/WeightedL1.lean`). -/
def derivativeLipschitzBound (p : CompPoly L) (R : Fin L → K) : K :=
  ∑ i, (p.pderiv i).lipschitzBound R

/-- A bound on `‖p.evalBanach a‖` from bounds `R i ≥ ‖a i‖` in an algebra whose unit has norm
at most `u`: an embedded rational constant `r` contributes `|r| * u`, a rational scalar `r`
the factor `|r|`. -/
@[simp] def normBoundU (u : K) : CompPoly L → (Fin L → K) → K
  | .C r, _ => ((|r| : ℚ) : K) * u
  | .X i, R => R i
  | .add p q, R => p.normBoundU u R + q.normBoundU u R
  | .sub p q, R => p.normBoundU u R + q.normBoundU u R
  | .mul p q, R => p.normBoundU u R * q.normBoundU u R
  | .neg p, R => p.normBoundU u R
  | .smul r p, R => ((|r| : ℚ) : K) * p.normBoundU u R

/-- A Lipschitz constant of `a ↦ p.evalBanach a` on the ball `‖a i‖ ≤ R i`, with respect to
the sup norm `‖a - b‖`, in an algebra whose unit has norm at most `u`. A variable contributes
`1` (the increment itself), a product reads the values of its factors through `normBoundU u`. -/
@[simp] def lipschitzBoundU (u : K) : CompPoly L → (Fin L → K) → K
  | .C _, _ => 0
  | .X _, _ => 1
  | .add p q, R => p.lipschitzBoundU u R + q.lipschitzBoundU u R
  | .sub p q, R => p.lipschitzBoundU u R + q.lipschitzBoundU u R
  | .mul p q, R =>
      p.lipschitzBoundU u R * q.normBoundU u R + p.normBoundU u R * q.lipschitzBoundU u R
  | .neg p, R => p.lipschitzBoundU u R
  | .smul r p, R => ((|r| : ℚ) : K) * p.lipschitzBoundU u R

/-- The value recursion for a norm `φ` with product constant `κ`, `φ (x y) ≤ κ φ x φ y`, and
unit value `u ≥ φ 1`: the product clause is `κ N_p N_q`, an embedded constant contributes
`|r| * u`. -/
@[simp] def normBoundK (κ u : K) : CompPoly L → (Fin L → K) → K
  | .C r, _ => ((|r| : ℚ) : K) * u
  | .X i, R => R i
  | .add p q, R => p.normBoundK κ u R + q.normBoundK κ u R
  | .sub p q, R => p.normBoundK κ u R + q.normBoundK κ u R
  | .mul p q, R => κ * p.normBoundK κ u R * q.normBoundK κ u R
  | .neg p, R => p.normBoundK κ u R
  | .smul r p, R => ((|r| : ℚ) : K) * p.normBoundK κ u R

/-- The first-order (directional) recursion for a norm `φ` with product constant `κ` and unit
value `u ≥ φ 1`: a variable contributes `1`, the product clause is `κ (L_p N_q + N_p L_q)` with
`N = normBoundK κ u`. -/
@[simp] def lipschitzBoundK (κ u : K) : CompPoly L → (Fin L → K) → K
  | .C _, _ => 0
  | .X _, _ => 1
  | .add p q, R => p.lipschitzBoundK κ u R + q.lipschitzBoundK κ u R
  | .sub p q, R => p.lipschitzBoundK κ u R + q.lipschitzBoundK κ u R
  | .mul p q, R =>
      κ * (p.lipschitzBoundK κ u R * q.normBoundK κ u R +
        p.normBoundK κ u R * q.lipschitzBoundK κ u R)
  | .neg p, R => p.lipschitzBoundK κ u R
  | .smul r p, R => ((|r| : ℚ) : K) * p.lipschitzBoundK κ u R

@[simp] theorem normBound_add_op (p q : CompPoly L) (R : Fin L → K) :
    (p + q).normBound R = p.normBound R + q.normBound R := rfl

@[simp] theorem normBound_sub_op (p q : CompPoly L) (R : Fin L → K) :
    (p - q).normBound R = p.normBound R + q.normBound R := rfl

@[simp] theorem normBound_mul_op (p q : CompPoly L) (R : Fin L → K) :
    (p * q).normBound R = p.normBound R * q.normBound R := rfl

@[simp] theorem normBoundU_add_op (u : K) (p q : CompPoly L) (R : Fin L → K) :
    (p + q).normBoundU u R = p.normBoundU u R + q.normBoundU u R := rfl

@[simp] theorem normBoundU_sub_op (u : K) (p q : CompPoly L) (R : Fin L → K) :
    (p - q).normBoundU u R = p.normBoundU u R + q.normBoundU u R := rfl

@[simp] theorem normBoundU_mul_op (u : K) (p q : CompPoly L) (R : Fin L → K) :
    (p * q).normBoundU u R = p.normBoundU u R * q.normBoundU u R := rfl

/-- At `u = 1` the unit-norm value bound is `normBound`. -/
theorem normBoundU_one (p : CompPoly L) (R : Fin L → K) : p.normBoundU 1 R = p.normBound R := by
  induction p with
  | C r => exact mul_one _
  | X i => rfl
  | add p q ihp ihq => simp only [normBoundU, normBound, ihp, ihq]
  | sub p q ihp ihq => simp only [normBoundU, normBound, ihp, ihq]
  | mul p q ihp ihq => simp only [normBoundU, normBound, ihp, ihq]
  | neg p ih => simp only [normBoundU, normBound, ih]
  | smul r p ih => simp only [normBoundU, normBound, ih]

/-- At `u = 1` the unit-norm Lipschitz constant is `lipschitzBound`. -/
theorem lipschitzBoundU_one (p : CompPoly L) (R : Fin L → K) :
    p.lipschitzBoundU 1 R = p.lipschitzBound R := by
  induction p with
  | C r => rfl
  | X i => rfl
  | add p q ihp ihq => simp only [lipschitzBoundU, lipschitzBound, ihp, ihq]
  | sub p q ihp ihq => simp only [lipschitzBoundU, lipschitzBound, ihp, ihq]
  | mul p q ihp ihq => simp only [lipschitzBoundU, lipschitzBound, normBoundU_one, ihp, ihq]
  | neg p ih => simp only [lipschitzBoundU, lipschitzBound, ih]
  | smul r p ih => simp only [lipschitzBoundU, lipschitzBound, ih]

/-- For a unit of norm one the directional recursion and the sum of the value bounds of the formal
partials agree: `lipschitzBound p R = derivativeBound p R`. (With a unit parameter they differ:
`lipschitzBoundU u (X i) R = 1`, while the value bound of the partial `∂X = 1` is `u`.) -/
theorem lipschitzBound_eq_derivativeBound (p : CompPoly L) (R : Fin L → K) :
    p.lipschitzBound R = p.derivativeBound R := by
  induction p with
  | C r => simp [derivativeBound]
  | X j =>
      rw [derivativeBound, Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
      simp
  | add p q ihp ihq =>
      rw [derivativeBound] at ihp ihq ⊢
      simp only [pderiv, normBound, lipschitzBound, Finset.sum_add_distrib, ihp, ihq]
  | sub p q ihp ihq =>
      rw [derivativeBound] at ihp ihq ⊢
      simp only [pderiv, normBound, lipschitzBound, Finset.sum_add_distrib, ihp, ihq]
  | mul p q ihp ihq =>
      rw [derivativeBound] at ihp ihq ⊢
      simp only [pderiv, normBound, lipschitzBound, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ihp, ihq]
  | neg p ih =>
      rw [derivativeBound] at ih ⊢
      simp only [pderiv, normBound, lipschitzBound, ih]
  | smul r p ih =>
      rw [derivativeBound] at ih ⊢
      simp only [pderiv, normBound, lipschitzBound, ← Finset.mul_sum, ih]

end Defs

/-- **Scaling of the product constant.** The `κ`-recursion is `1/κ` times the unit-norm
recursion at the scaled unit value `κ * u` and the scaled radii `κ • R`. -/
theorem normBoundK_scale {K : Type*} [Field K] (κ u : K) (p : CompPoly L) (R : Fin L → K) :
    κ * p.normBoundK κ u R = p.normBoundU (κ * u) (κ • R) := by
  induction p with
  | C r => exact mul_left_comm _ _ _
  | X i => rfl
  | add p q ihp ihq => simp only [normBoundK, normBoundU, mul_add, ihp, ihq]
  | sub p q ihp ihq => simp only [normBoundK, normBoundU, mul_add, ihp, ihq]
  | mul p q ihp ihq =>
      simp only [normBoundK, normBoundU, ← ihp, ← ihq]
      ring
  | neg p ih => simp only [normBoundK, normBoundU, ih]
  | smul r p ih => simp only [normBoundK, normBoundU, ← ih, mul_left_comm κ]

/-- **Scaling of the directional recursion.** The `κ`-recursion is the unit-norm directional
recursion at the scaled unit value `κ * u` and the scaled radii `κ • R`. -/
theorem lipschitzBoundK_scale {K : Type*} [Field K] (κ u : K) (p : CompPoly L)
    (R : Fin L → K) : p.lipschitzBoundK κ u R = p.lipschitzBoundU (κ * u) (κ • R) := by
  induction p with
  | C r => rfl
  | X i => rfl
  | add p q ihp ihq => simp only [lipschitzBoundK, lipschitzBoundU, ihp, ihq]
  | sub p q ihp ihq => simp only [lipschitzBoundK, lipschitzBoundU, ihp, ihq]
  | mul p q ihp ihq =>
      simp only [lipschitzBoundK, lipschitzBoundU, ← normBoundK_scale, ihp, ihq]
      ring
  | neg p ih => simp only [lipschitzBoundK, lipschitzBoundU, ih]
  | smul r p ih => simp only [lipschitzBoundK, lipschitzBoundU, ih]

section Cast

variable {K : Type*} [DivisionRing K] [CharZero K]

/-- The exact rational bound casts to the bound computed over `K`. -/
@[norm_cast] theorem normBound_ratCast (p : CompPoly L) (R : Fin L → ℚ) :
    ((p.normBound R : ℚ) : K) = p.normBound (fun i => (R i : K)) := by
  induction p with
  | C r => simp
  | X i => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [ihp, ihq]
  | neg p ih => simp [ih]
  | smul r p ih => simp [ih]

/-- The exact rational Lipschitz constant casts to the constant computed over `K`. -/
@[norm_cast] theorem lipschitzBound_ratCast (p : CompPoly L) (R : Fin L → ℚ) :
    ((p.lipschitzBound R : ℚ) : K) = p.lipschitzBound (fun i => (R i : K)) := by
  induction p with
  | C r => simp
  | X i => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [normBound_ratCast, ihp, ihq]
  | neg p ih => simp [ih]
  | smul r p ih => simp [ih]

/-- The exact rational value recursion with a product constant casts to the recursion over
`ℝ`. -/
theorem normBoundK_ratCast {L : ℕ} (κ u : ℚ) (p : CompPoly L)
    (R : Fin L → ℚ) :
    ((p.normBoundK κ u R : ℚ) : ℝ) = p.normBoundK (κ : ℝ) (u : ℝ) (fun i => (R i : ℝ)) := by
  induction p with
  | C r => simp
  | X i => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [ihp, ihq]
  | neg p ih => simp [ih]
  | smul r p ih => simp [ih]

/-- The exact rational first-order recursion with a product constant casts to the recursion
over `ℝ`. -/
theorem lipschitzBoundK_ratCast {L : ℕ} (κ u : ℚ) (p : CompPoly L)
    (R : Fin L → ℚ) :
    ((p.lipschitzBoundK κ u R : ℚ) : ℝ) =
      p.lipschitzBoundK (κ : ℝ) (u : ℝ) (fun i => (R i : ℝ)) := by
  induction p with
  | C r => simp
  | X i => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [normBoundK_ratCast, ihp, ihq]
  | neg p ih => simp [ih]
  | smul r p ih => simp [ih]

@[norm_cast] theorem derivativeBound_ratCast (p : CompPoly L) (R : Fin L → ℚ) :
    ((derivativeBound p R : ℚ) : K) = derivativeBound p (fun i => (R i : K)) := by
  simp [derivativeBound, normBound_ratCast]

@[norm_cast] theorem derivativeLipschitzBound_ratCast (p : CompPoly L) (R : Fin L → ℚ) :
    ((derivativeLipschitzBound p R : ℚ) : K) =
      derivativeLipschitzBound p (fun i => (R i : K)) := by
  simp [derivativeLipschitzBound, lipschitzBound_ratCast]

end Cast

/-- The derivative Lipschitz constant of a univariate polynomial is the Lipschitz constant of
its formal derivative. General in `P`, `K`. -/
theorem derivativeLipschitzBound_one {K : Type*} [DivisionRing K] (P : CompPoly 1)
    (R : Fin 1 → K) : P.derivativeLipschitzBound R = (P.pderiv 0).lipschitzBound R := by
  simp [CompPoly.derivativeLipschitzBound]

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem normBound_nonneg (p : CompPoly L) (R : Fin L → K) (hR : ∀ i, 0 ≤ R i) :
    0 ≤ p.normBound R := by
  induction p with
  | C r => exact Rat.cast_nonneg.mpr (abs_nonneg r)
  | X i => exact hR i
  | add p q ihp ihq => exact add_nonneg ihp ihq
  | sub p q ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq => exact mul_nonneg ihp ihq
  | neg p ih => exact ih
  | smul r p ih => exact mul_nonneg (Rat.cast_nonneg.mpr (abs_nonneg r)) ih

theorem lipschitzBound_nonneg (p : CompPoly L) (R : Fin L → K) (hR : ∀ i, 0 ≤ R i) :
    0 ≤ p.lipschitzBound R := by
  induction p with
  | C r => exact le_rfl
  | X i => exact zero_le_one
  | add p q ihp ihq => exact add_nonneg ihp ihq
  | sub p q ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq =>
      exact add_nonneg (mul_nonneg ihp (normBound_nonneg q R hR))
        (mul_nonneg (normBound_nonneg p R hR) ihq)
  | neg p ih => exact ih
  | smul r p ih => exact mul_nonneg (Rat.cast_nonneg.mpr (abs_nonneg r)) ih

theorem derivativeBound_nonneg (p : CompPoly L) (R : Fin L → K) (hR : ∀ i, 0 ≤ R i) :
    0 ≤ derivativeBound p R :=
  Finset.sum_nonneg fun _ _ => normBound_nonneg _ R hR

theorem derivativeLipschitzBound_nonneg (p : CompPoly L) (R : Fin L → K)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ derivativeLipschitzBound p R :=
  Finset.sum_nonneg fun _ _ => lipschitzBound_nonneg _ R hR

theorem normBoundU_nonneg (p : CompPoly L) {u : K} (hu : 0 ≤ u) (R : Fin L → K)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ p.normBoundU u R := by
  induction p with
  | C r => exact mul_nonneg (Rat.cast_nonneg.mpr (abs_nonneg r)) hu
  | X i => exact hR i
  | add p q ihp ihq => exact add_nonneg ihp ihq
  | sub p q ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq => exact mul_nonneg ihp ihq
  | neg p ih => exact ih
  | smul r p ih => exact mul_nonneg (Rat.cast_nonneg.mpr (abs_nonneg r)) ih

theorem lipschitzBoundU_nonneg (p : CompPoly L) {u : K} (hu : 0 ≤ u) (R : Fin L → K)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ p.lipschitzBoundU u R := by
  induction p with
  | C r => exact le_rfl
  | X i => exact zero_le_one
  | add p q ihp ihq => exact add_nonneg ihp ihq
  | sub p q ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq =>
      exact add_nonneg (mul_nonneg ihp (normBoundU_nonneg q hu R hR))
        (mul_nonneg (normBoundU_nonneg p hu R hR) ihq)
  | neg p ih => exact ih
  | smul r p ih => exact mul_nonneg (Rat.cast_nonneg.mpr (abs_nonneg r)) ih

/-- The unit-norm value bound is monotone in nonnegative radii. -/
theorem normBoundU_mono (p : CompPoly L) {u : K} (hu : 0 ≤ u) {R S : Fin L → K}
    (hR : ∀ i, 0 ≤ R i) (hRS : ∀ i, R i ≤ S i) : p.normBoundU u R ≤ p.normBoundU u S := by
  have hS : ∀ i, 0 ≤ S i := fun i => (hR i).trans (hRS i)
  induction p with
  | C r => exact le_rfl
  | X i => exact hRS i
  | add p q ihp ihq => exact add_le_add ihp ihq
  | sub p q ihp ihq => exact add_le_add ihp ihq
  | mul p q ihp ihq =>
      exact mul_le_mul ihp ihq (normBoundU_nonneg q hu R hR) (normBoundU_nonneg p hu S hS)
  | neg p ih => exact ih
  | smul r p ih => exact mul_le_mul_of_nonneg_left ih (Rat.cast_nonneg.mpr (abs_nonneg r))

/-- The unit-norm directional recursion is monotone in nonnegative radii. -/
theorem lipschitzBoundU_mono (p : CompPoly L) {u : K} (hu : 0 ≤ u) {R S : Fin L → K}
    (hR : ∀ i, 0 ≤ R i) (hRS : ∀ i, R i ≤ S i) :
    p.lipschitzBoundU u R ≤ p.lipschitzBoundU u S := by
  have hS : ∀ i, 0 ≤ S i := fun i => (hR i).trans (hRS i)
  induction p with
  | C r => exact le_rfl
  | X _ => exact le_rfl
  | add p q ihp ihq => exact add_le_add ihp ihq
  | sub p q ihp ihq => exact add_le_add ihp ihq
  | mul p q ihp ihq =>
      exact add_le_add
        (mul_le_mul ihp (normBoundU_mono q hu hR hRS) (normBoundU_nonneg q hu R hR)
          (lipschitzBoundU_nonneg p hu S hS))
        (mul_le_mul (normBoundU_mono p hu hR hRS) ihq (lipschitzBoundU_nonneg q hu R hR)
          (normBoundU_nonneg p hu S hS))
  | neg p ih => exact ih
  | smul r p ih => exact mul_le_mul_of_nonneg_left ih (Rat.cast_nonneg.mpr (abs_nonneg r))

end Order

/-- The syntactic norm bound is monotone in nonnegative radii. -/
theorem normBound_mono (p : CompPoly L) {R S : Fin L → ℝ} (hR : ∀ i, 0 ≤ R i)
    (hRS : ∀ i, R i ≤ S i) : p.normBound R ≤ p.normBound S := by
  have hS : ∀ i, 0 ≤ S i := fun i => (hR i).trans (hRS i)
  induction p with
  | C r => exact le_rfl
  | X i => exact hRS i
  | add p q ihp ihq => exact add_le_add ihp ihq
  | sub p q ihp ihq => exact add_le_add ihp ihq
  | mul p q ihp ihq =>
      exact mul_le_mul ihp ihq (CompPoly.normBound_nonneg q R hR)
        (CompPoly.normBound_nonneg p S hS)
  | neg p ih => exact ih
  | smul r p ih => exact mul_le_mul_of_nonneg_left ih (Rat.cast_nonneg.mpr (abs_nonneg r))

/-- The syntactic Lipschitz constant is monotone in nonnegative radii. -/
theorem lipschitzBound_mono (p : CompPoly L) {R S : Fin L → ℝ} (hR : ∀ i, 0 ≤ R i)
    (hRS : ∀ i, R i ≤ S i) : p.lipschitzBound R ≤ p.lipschitzBound S := by
  have hS : ∀ i, 0 ≤ S i := fun i => (hR i).trans (hRS i)
  induction p with
  | C r => exact le_rfl
  | X _ => exact le_rfl
  | add p q ihp ihq => exact add_le_add ihp ihq
  | sub p q ihp ihq => exact add_le_add ihp ihq
  | mul p q ihp ihq =>
      exact add_le_add
        (mul_le_mul ihp (normBound_mono q hR hRS) (CompPoly.normBound_nonneg q R hR)
          (CompPoly.lipschitzBound_nonneg p S hS))
        (mul_le_mul (normBound_mono p hR hRS) ihq (CompPoly.lipschitzBound_nonneg q R hR)
          (CompPoly.normBound_nonneg p S hS))
  | neg p ih => exact ih
  | smul r p ih => exact mul_le_mul_of_nonneg_left ih (Rat.cast_nonneg.mpr (abs_nonneg r))

/-- The derivative Lipschitz constant is monotone in nonnegative radii. -/
theorem derivativeLipschitzBound_mono (p : CompPoly L) {R S : Fin L → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hRS : ∀ i, R i ≤ S i) :
    p.derivativeLipschitzBound R ≤ p.derivativeLipschitzBound S :=
  Finset.sum_le_sum fun _ _ => lipschitzBound_mono _ hR hRS

section UnitNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u : ℝ}

/-- The unit-norm value bound is a bound on the completed evaluation in an algebra with
`‖1‖ ≤ u`. -/
theorem norm_evalBanach_le_of_norm_one_le (p : CompPoly L) (a : Fin L → A) (R : Fin L → ℝ)
    (hu : ‖(1 : A)‖ ≤ u) (ha : ∀ i, ‖a i‖ ≤ R i) :
    ‖p.evalBanach a‖ ≤ p.normBoundU u R := by
  induction p with
  | C r =>
      simp only [evalBanach, normBoundU, Rat.cast_abs]
      rw [norm_algebraMap, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  | X i => simpa [evalBanach] using ha i
  | add p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      exact (norm_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      exact (norm_sub_le _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      exact (norm_mul_le _ _).trans
        (mul_le_mul ihp ihq (norm_nonneg _) ((norm_nonneg _).trans ihp))
  | neg p ih => simpa [evalBanach] using ih
  | smul r p ih =>
      simp only [evalBanach, normBoundU, Rat.cast_abs]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

/-- The unit-norm Lipschitz constant controls the difference of two completed evaluations
whose inputs stay in the ball `‖·‖ ≤ R i`, in an algebra with `‖1‖ ≤ u`. -/
theorem norm_evalBanach_sub_le_of_norm_one_le (p : CompPoly L) (a b : Fin L → A)
    (R : Fin L → ℝ) (hu : ‖(1 : A)‖ ≤ u) (ha : ∀ i, ‖a i‖ ≤ R i) (hb : ∀ i, ‖b i‖ ≤ R i) :
    ‖p.evalBanach a - p.evalBanach b‖ ≤ p.lipschitzBoundU u R * ‖a - b‖ := by
  have hR : ∀ i, 0 ≤ R i := fun i => (norm_nonneg _).trans (ha i)
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  induction p with
  | C r => simp [evalBanach]
  | X i => simpa [evalBanach] using norm_le_pi_norm (a - b) i
  | add p q ihp ihq =>
      simp only [evalBanach, lipschitzBoundU]
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
      simp only [evalBanach, lipschitzBoundU]
      rw [sub_sub_sub_comm, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
      simp only [evalBanach, lipschitzBoundU]
      have hsplit : p.evalBanach a * q.evalBanach a - p.evalBanach b * q.evalBanach b
          = (p.evalBanach a - p.evalBanach b) * q.evalBanach b
            + p.evalBanach a * (q.evalBanach a - q.evalBanach b) := by ring
      rw [hsplit, add_mul]
      have h1 := mul_le_mul ihp (norm_evalBanach_le_of_norm_one_le q b R hu hb) (norm_nonneg _)
        (mul_nonneg (lipschitzBoundU_nonneg p hu0 R hR) (norm_nonneg _))
      have h2 := mul_le_mul (norm_evalBanach_le_of_norm_one_le p a R hu ha) ihq (norm_nonneg _)
        (normBoundU_nonneg p hu0 R hR)
      rw [mul_right_comm] at h1
      rw [← mul_assoc] at h2
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans (add_le_add h1 h2))
  | neg p ih =>
      simp only [evalBanach, lipschitzBoundU]
      rw [neg_sub_neg, norm_sub_rev]
      exact ih
  | smul r p ih =>
      simp only [evalBanach, lipschitzBoundU, Rat.cast_abs]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

end UnitNorm

section Normed

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- The syntactic norm bound is a bound on the completed evaluation. -/
theorem norm_evalBanach_le (p : CompPoly L) (a : Fin L → A) (R : Fin L → ℝ)
    (ha : ∀ i, ‖a i‖ ≤ R i) :
    ‖p.evalBanach a‖ ≤ p.normBound R := by
  rw [← normBoundU_one]
  exact norm_evalBanach_le_of_norm_one_le p a R norm_one.le ha

/-- The syntactic Lipschitz constant controls the difference of two completed evaluations
whose inputs stay in the ball `‖·‖ ≤ R i`, with respect to the sup norm of the inputs. -/
theorem norm_evalBanach_sub_le (p : CompPoly L) (a b : Fin L → A) (R : Fin L → ℝ)
    (ha : ∀ i, ‖a i‖ ≤ R i) (hb : ∀ i, ‖b i‖ ≤ R i) :
    ‖p.evalBanach a - p.evalBanach b‖ ≤ p.lipschitzBound R * ‖a - b‖ := by
  rw [← lipschitzBoundU_one]
  exact norm_evalBanach_sub_le_of_norm_one_le p a b R norm_one.le ha hb

/-- Coordinatewise face: inputs differing by at most `d` in every coordinate. -/
theorem norm_evalBanach_sub_le_of_forall_le (p : CompPoly L) (a b : Fin L → A)
    (R : Fin L → ℝ) (d : ℝ) (ha : ∀ i, ‖a i‖ ≤ R i) (hb : ∀ i, ‖b i‖ ≤ R i)
    (hd : ∀ i, ‖a i - b i‖ ≤ d) (hd0 : 0 ≤ d) :
    ‖p.evalBanach a - p.evalBanach b‖ ≤ p.lipschitzBound R * d :=
  (norm_evalBanach_sub_le p a b R ha hb).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hd0).mpr fun i => hd i)
    (lipschitzBound_nonneg p R fun i => (norm_nonneg _).trans (ha i)))


/-- Derivative-direction bound in sum form: for inputs in the ball `‖x i‖ ≤ R i` and a
sup-normed direction `h`, `‖∑ i, (∂ᵢp)(x) * h i‖ ≤ derivativeBound p R * ‖h‖`.
Geometry-free: the Chebyshev face `CompPoly.Chebyshev.norm_derivative_apply_le` follows
from it at the symmetrized inputs. -/
theorem norm_sum_pderiv_mul_le (p : CompPoly L) (x : Fin L → A) (R : Fin L → ℝ)
    (hx : ∀ i, ‖x i‖ ≤ R i) (h : Fin L → A) :
    ‖∑ i, (p.pderiv i).evalBanach x * h i‖ ≤ p.derivativeBound R * ‖h‖ :=
  (RadiiPolynomial.NormHelpers.norm_sum_mul_pi_le _ h).trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => norm_evalBanach_le _ x R hx) (norm_nonneg _))

/-- Derivative-difference bound in sum form: for inputs `x`, `y` in the ball `‖· i‖ ≤ R i`
that differ by at most `d` in every coordinate, and a sup-normed direction `h`,
`‖∑ i, ((∂ᵢp)(x) - (∂ᵢp)(y)) * h i‖ ≤ derivativeLipschitzBound p R * d * ‖h‖`.
Geometry-free: the Chebyshev face `CompPoly.Chebyshev.norm_derivative_sub_apply_le` follows
from it at the symmetrized inputs. -/
theorem norm_sum_pderiv_sub_mul_le (p : CompPoly L) (x y : Fin L → A) (R : Fin L → ℝ) (d : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ R i) (hy : ∀ i, ‖y i‖ ≤ R i) (hd : ∀ i, ‖x i - y i‖ ≤ d) (hd0 : 0 ≤ d)
    (h : Fin L → A) :
    ‖∑ i, ((p.pderiv i).evalBanach x - (p.pderiv i).evalBanach y) * h i‖ ≤
      p.derivativeLipschitzBound R * d * ‖h‖ := by
  refine (RadiiPolynomial.NormHelpers.norm_sum_mul_pi_le _ h).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [derivativeLipschitzBound, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    norm_evalBanach_sub_le_of_forall_le _ x y R d hx hy hd hd0

end Normed

section Centred

/-! Centred bounds. On the centred ball `‖b i‖ ≤ β i`, `‖a i - b i‖ ≤ δ i`, the value difference
satisfies `‖p(a) - p(b)‖ ≤ p̂(β + δ) - p̂(β)` with `p̂ = normBound p`
(`norm_evalBanach_sub_le_centred`), and `derivativeCentredBound p β δ` sums the same difference
over the formal partials. -/

/-- **Centred derivative majorant.**  For the ball `‖b i‖ ≤ β i`, `‖a i − b i‖ ≤ δ i`, the sum over
the formal partials `∂ᵢ p` of `p̂ᵢ(β + δ) − p̂ᵢ(β)`, where `p̂ᵢ = normBound (∂ᵢ p)` is the
syntactic absolute-value majorant of `∂ᵢ p`.  Any `DivisionRing` (`ℚ`: computable mirror). -/
def derivativeCentredBound {K : Type*} [DivisionRing K] (p : CompPoly L) (β δ : Fin L → K) : K :=
  ∑ i, ((p.pderiv i).normBound (β + δ) - (p.pderiv i).normBound β)

/-- For a unit of norm one the centred derivative majorant is the centred difference of the
directional recursion. -/
theorem derivativeCentredBound_eq_lipschitzBound_sub {K : Type*} [DivisionRing K]
    (p : CompPoly L) (β δ : Fin L → K) :
    p.derivativeCentredBound β δ = p.lipschitzBound (β + δ) - p.lipschitzBound β := by
  simp only [derivativeCentredBound, Finset.sum_sub_distrib, lipschitzBound_eq_derivativeBound,
    derivativeBound]

section UnitNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u : ℝ}

/-- **Centred value majorant** in an algebra with `‖1‖ ≤ u`:
`‖p(a) − p(b)‖ ≤ normBoundU u p (β + δ) − normBoundU u p β` on the centred ball. -/
theorem norm_evalBanach_sub_le_centred_of_norm_one_le (p : CompPoly L) (a b : Fin L → A)
    (β δ : Fin L → ℝ) (hu : ‖(1 : A)‖ ≤ u) (hb : ∀ i, ‖b i‖ ≤ β i)
    (hab : ∀ i, ‖a i - b i‖ ≤ δ i) :
    ‖p.evalBanach a - p.evalBanach b‖ ≤ p.normBoundU u (β + δ) - p.normBoundU u β := by
  have hβ : ∀ i, 0 ≤ β i := fun i => (norm_nonneg _).trans (hb i)
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  have ha : ∀ i, ‖a i‖ ≤ (β + δ) i := fun i => by
    rw [Pi.add_apply]; linarith [norm_le_insert' (a i) (b i), hb i, hab i]
  induction p with
  | C r => simp [evalBanach]
  | X i => simpa [evalBanach] using hab i
  | add p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
  | sub p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (by linarith)
  | mul p q ihp ihq =>
      simp only [evalBanach, normBoundU]
      have hsplit : p.evalBanach a * q.evalBanach a - p.evalBanach b * q.evalBanach b
          = (p.evalBanach a - p.evalBanach b) * q.evalBanach a
            + p.evalBanach b * (q.evalBanach a - q.evalBanach b) := by ring
      rw [hsplit]
      have h1 := mul_le_mul ihp (norm_evalBanach_le_of_norm_one_le q a _ hu ha) (norm_nonneg _)
        ((norm_nonneg _).trans ihp)
      have h2 := mul_le_mul (norm_evalBanach_le_of_norm_one_le p b β hu hb) ihq (norm_nonneg _)
        (normBoundU_nonneg p hu0 β hβ)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans h1)
        ((norm_mul_le _ _).trans h2)).trans_eq ?_)
      ring
  | neg p ih =>
      simp only [evalBanach, normBoundU]
      rw [neg_sub_neg, norm_sub_rev]
      exact ih
  | smul r p ih =>
      simp only [evalBanach, normBoundU, Rat.cast_abs]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← mul_sub]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

end UnitNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- **Centred value majorant**: `‖p(a) − p(b)‖ ≤ p̂(β + δ) − p̂(β)` on the centred ball. -/
theorem norm_evalBanach_sub_le_centred (p : CompPoly L) (a b : Fin L → A) (β δ : Fin L → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ β i) (hab : ∀ i, ‖a i - b i‖ ≤ δ i) :
    ‖p.evalBanach a - p.evalBanach b‖ ≤ p.normBound (β + δ) - p.normBound β := by
  rw [← normBoundU_one, ← normBoundU_one]
  exact norm_evalBanach_sub_le_centred_of_norm_one_le p a b β δ norm_one.le hb hab

/-- The centred majorant is nonnegative on nonnegative radii (the value lemma at `A = ℝ`). -/
theorem derivativeCentredBound_nonneg (p : CompPoly L) (β δ : Fin L → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hδ : ∀ i, 0 ≤ δ i) : 0 ≤ derivativeCentredBound p β δ :=
  Finset.sum_nonneg fun i _ => (norm_nonneg _).trans
    (norm_evalBanach_sub_le_centred (A := ℝ) (p.pderiv i) (β + δ) β β δ
      (fun j => (Real.norm_eq_abs _).trans_le (abs_of_nonneg (hβ j)).le)
      (fun j => by rw [Pi.add_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg (hδ j)]))

end Centred

section Directional

/-! Directional derivative bounds. For a direction `h`, the derivative of `a ↦ p.evalBanach a`
applied to `h` is `∑ i, (∂ᵢp)(a) * h i`; it obeys the product rule, so it is bounded by the
directional recursion `lipschitzBoundU u` (`norm_sum_pderiv_mul_le_lipschitzBoundU`) and its
variation on the centred ball by the centred difference of that recursion
(`norm_sum_pderiv_sub_mul_le_lipschitzBoundU_centred`). The partials are not evaluated as
polynomials in their own right, so the constants `1` that differentiation creates are not read
as elements of norm `u`. -/

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u : ℝ}

private theorem sum_pderiv_mul_C (r : ℚ) (x h : Fin L → A) :
    ∑ i, ((C r : CompPoly L).pderiv i).evalBanach x * h i = 0 := by
  simp [evalBanach]

private theorem sum_pderiv_mul_X (j : Fin L) (x h : Fin L → A) :
    ∑ i, ((X j : CompPoly L).pderiv i).evalBanach x * h i = h j := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [evalBanach, hij]) (by simp)]
  simp [evalBanach]

private theorem sum_pderiv_mul_add (p q : CompPoly L) (x h : Fin L → A) :
    ∑ i, ((CompPoly.add p q).pderiv i).evalBanach x * h i =
      ∑ i, (p.pderiv i).evalBanach x * h i + ∑ i, (q.pderiv i).evalBanach x * h i := by
  simp only [pderiv, evalBanach, add_mul, Finset.sum_add_distrib]

private theorem sum_pderiv_mul_sub (p q : CompPoly L) (x h : Fin L → A) :
    ∑ i, ((CompPoly.sub p q).pderiv i).evalBanach x * h i =
      ∑ i, (p.pderiv i).evalBanach x * h i - ∑ i, (q.pderiv i).evalBanach x * h i := by
  simp only [pderiv, evalBanach, sub_mul, Finset.sum_sub_distrib]

private theorem sum_pderiv_mul_mul (p q : CompPoly L) (x h : Fin L → A) :
    ∑ i, ((CompPoly.mul p q).pderiv i).evalBanach x * h i =
      (∑ i, (p.pderiv i).evalBanach x * h i) * q.evalBanach x +
        p.evalBanach x * ∑ i, (q.pderiv i).evalBanach x * h i := by
  simp only [pderiv, evalBanach]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_pderiv_mul_neg (p : CompPoly L) (x h : Fin L → A) :
    ∑ i, ((CompPoly.neg p).pderiv i).evalBanach x * h i =
      -∑ i, (p.pderiv i).evalBanach x * h i := by
  simp only [pderiv, evalBanach, neg_mul, Finset.sum_neg_distrib]

private theorem sum_pderiv_mul_smul (r : ℚ) (p : CompPoly L) (x h : Fin L → A) :
    ∑ i, ((CompPoly.smul r p).pderiv i).evalBanach x * h i =
      ((r : ℚ) : ℝ) • ∑ i, (p.pderiv i).evalBanach x * h i := by
  simp only [pderiv, evalBanach, smul_mul_assoc, ← Finset.smul_sum]

/-- **Directional derivative bound** in an algebra with `‖1‖ ≤ u`: for inputs in the ball
`‖x i‖ ≤ R i` and a sup-normed direction `h`,
`‖∑ i, (∂ᵢp)(x) * h i‖ ≤ lipschitzBoundU u p R * ‖h‖`. -/
theorem norm_sum_pderiv_mul_le_lipschitzBoundU (p : CompPoly L) (x : Fin L → A)
    (R : Fin L → ℝ) (hu : ‖(1 : A)‖ ≤ u) (hx : ∀ i, ‖x i‖ ≤ R i) (h : Fin L → A) :
    ‖∑ i, (p.pderiv i).evalBanach x * h i‖ ≤ p.lipschitzBoundU u R * ‖h‖ := by
  have hR : ∀ i, 0 ≤ R i := fun i => (norm_nonneg _).trans (hx i)
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  induction p with
  | C r =>
      rw [sum_pderiv_mul_C, norm_zero, lipschitzBoundU, zero_mul]
  | X j =>
      rw [sum_pderiv_mul_X, lipschitzBoundU, one_mul]
      exact norm_le_pi_norm h j
  | add p q ihp ihq =>
      rw [sum_pderiv_mul_add, lipschitzBoundU, add_mul]
      exact (norm_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
      rw [sum_pderiv_mul_sub, lipschitzBoundU, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
      rw [sum_pderiv_mul_mul, lipschitzBoundU]
      have h1 := mul_le_mul ihp (norm_evalBanach_le_of_norm_one_le q x R hu hx) (norm_nonneg _)
        (mul_nonneg (lipschitzBoundU_nonneg p hu0 R hR) (norm_nonneg _))
      have h2 := mul_le_mul (norm_evalBanach_le_of_norm_one_le p x R hu hx) ihq (norm_nonneg _)
        (normBoundU_nonneg p hu0 R hR)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans h1)
        ((norm_mul_le _ _).trans h2)).trans_eq ?_)
      ring
  | neg p ih =>
      rw [sum_pderiv_mul_neg, norm_neg, lipschitzBoundU]
      exact ih
  | smul r p ih =>
      rw [sum_pderiv_mul_smul, norm_smul, Real.norm_eq_abs, lipschitzBoundU, Rat.cast_abs,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

/-- **Centred directional derivative bound** in an algebra with `‖1‖ ≤ u`: on the centred ball
`‖b i‖ ≤ β i`, `‖a i − b i‖ ≤ δ i`, for a sup-normed direction `h`,
`‖∑ i, ((∂ᵢp)(a) − (∂ᵢp)(b)) * h i‖ ≤ (lipschitzBoundU u p (β + δ) − lipschitzBoundU u p β) * ‖h‖`.
The product case is the product rule with the centred value estimate of each factor. -/
theorem norm_sum_pderiv_sub_mul_le_lipschitzBoundU_centred (p : CompPoly L) (a b : Fin L → A)
    (β δ : Fin L → ℝ) (hu : ‖(1 : A)‖ ≤ u) (hb : ∀ i, ‖b i‖ ≤ β i)
    (hab : ∀ i, ‖a i - b i‖ ≤ δ i) (h : Fin L → A) :
    ‖∑ i, ((p.pderiv i).evalBanach a - (p.pderiv i).evalBanach b) * h i‖ ≤
      (p.lipschitzBoundU u (β + δ) - p.lipschitzBoundU u β) * ‖h‖ := by
  have hβ : ∀ i, 0 ≤ β i := fun i => (norm_nonneg _).trans (hb i)
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  have ha : ∀ i, ‖a i‖ ≤ (β + δ) i := fun i => by
    rw [Pi.add_apply]; linarith [norm_le_insert' (a i) (b i), hb i, hab i]
  have e : ∀ q : CompPoly L,
      ∑ i, ((q.pderiv i).evalBanach a - (q.pderiv i).evalBanach b) * h i =
        ∑ i, (q.pderiv i).evalBanach a * h i - ∑ i, (q.pderiv i).evalBanach b * h i := fun q => by
    rw [← Finset.sum_sub_distrib]
    simp only [sub_mul]
  rw [e]
  induction p with
  | C r => simp only [sum_pderiv_mul_C, sub_self, norm_zero, lipschitzBoundU, zero_mul, le_rfl]
  | X j => simp only [sum_pderiv_mul_X, sub_self, norm_zero, lipschitzBoundU, zero_mul, le_rfl]
  | add p q ihp ihq =>
      rw [sum_pderiv_mul_add, sum_pderiv_mul_add, lipschitzBoundU, lipschitzBoundU,
        add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add ihp ihq).trans_eq (by ring))
  | sub p q ihp ihq =>
      rw [sum_pderiv_mul_sub, sum_pderiv_mul_sub, lipschitzBoundU, lipschitzBoundU,
        sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans ((add_le_add ihp ihq).trans_eq (by ring))
  | mul p q ihp ihq =>
      rw [sum_pderiv_mul_mul, sum_pderiv_mul_mul, lipschitzBoundU, lipschitzBoundU]
      set Sa := ∑ i, (p.pderiv i).evalBanach a * h i
      set Sb := ∑ i, (p.pderiv i).evalBanach b * h i
      set Ta := ∑ i, (q.pderiv i).evalBanach a * h i
      set Tb := ∑ i, (q.pderiv i).evalBanach b * h i
      have hsplit : Sa * q.evalBanach a + p.evalBanach a * Ta - (Sb * q.evalBanach b +
          p.evalBanach b * Tb) = ((Sa - Sb) * q.evalBanach a +
            Sb * (q.evalBanach a - q.evalBanach b)) + ((p.evalBanach a - p.evalBanach b) * Ta +
            p.evalBanach b * (Ta - Tb)) := by ring
      rw [hsplit]
      have hSb := norm_sum_pderiv_mul_le_lipschitzBoundU p b β hu hb h
      have hTa := norm_sum_pderiv_mul_le_lipschitzBoundU q a (β + δ) hu ha h
      have hqa := norm_evalBanach_le_of_norm_one_le q a (β + δ) hu ha
      have hpb := norm_evalBanach_le_of_norm_one_le p b β hu hb
      have hq := norm_evalBanach_sub_le_centred_of_norm_one_le q a b β δ hu hb hab
      have hp := norm_evalBanach_sub_le_centred_of_norm_one_le p a b β δ hu hb hab
      have h1 := (norm_mul_le _ _).trans (mul_le_mul ihp hqa (norm_nonneg _)
        ((norm_nonneg _).trans ihp))
      have h2 := (norm_mul_le _ _).trans (mul_le_mul hSb hq (norm_nonneg _)
        (mul_nonneg (lipschitzBoundU_nonneg p hu0 β hβ) (norm_nonneg _)))
      have h3 := (norm_mul_le _ _).trans (mul_le_mul hp hTa (norm_nonneg _)
        ((norm_nonneg _).trans hp))
      have h4 := (norm_mul_le _ _).trans (mul_le_mul hpb ihq (norm_nonneg _)
        (normBoundU_nonneg p hu0 β hβ))
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        ((norm_add_le _ _).trans (add_le_add h3 h4))).trans_eq ?_)
      ring
  | neg p ih =>
      rw [sum_pderiv_mul_neg, sum_pderiv_mul_neg, neg_sub_neg, norm_sub_rev, lipschitzBoundU,
        lipschitzBoundU]
      exact ih
  | smul r p ih =>
      rw [sum_pderiv_mul_smul, sum_pderiv_mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        lipschitzBoundU, lipschitzBoundU, Rat.cast_abs, ← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

end Directional

section Anchored

/-! Centre-anchored difference bound. For `‖u‖ ≤ ρ`, `anchoredBound c ρ p` bounds the difference
quotient anchored at the rational centre `c` (embedded by `ratMap`):
`‖p(c + u) - p(c)‖ ≤ anchoredBound c ρ p · ‖u‖`. It is not a Lipschitz constant on the ball (for
`p = X·X`, `c = 0` it is `ρ`, while `x ↦ x²` has Lipschitz constant `2ρ` on the ball). The centre
values enter through `evalQ`, so the bound is computed in exact rational arithmetic. Holds in any
normed commutative real algebra whose unit has norm one; `anchoredBoundU c ρ u` is the bound in an
algebra with `‖1‖ ≤ u`, where an embedded centre value `evalQ q c` has norm at most `|evalQ q c| u`. -/

/-- Centre-anchored difference bound of `p` at the rational centre `c`, for displacements of norm at
most `ρ`. -/
def anchoredBound (c : Fin L → ℚ) (ρ : ℚ) : CompPoly L → ℚ
  | .C _ => 0
  | .X _ => 1
  | .add p q => anchoredBound c ρ p + anchoredBound c ρ q
  | .sub p q => anchoredBound c ρ p + anchoredBound c ρ q
  | .mul p q => anchoredBound c ρ p * |evalQ q c| + |evalQ p c| * anchoredBound c ρ q +
      anchoredBound c ρ p * anchoredBound c ρ q * ρ
  | .neg p => anchoredBound c ρ p
  | .smul r p => |r| * anchoredBound c ρ p

theorem anchoredBound_nonneg (c : Fin L → ℚ) {ρ : ℚ} (hρ : 0 ≤ ρ) (p : CompPoly L) :
    0 ≤ anchoredBound c ρ p := by
  induction p with
  | C _ => exact le_rfl
  | X _ => exact zero_le_one
  | add p q hp hq => exact add_nonneg hp hq
  | sub p q hp hq => exact add_nonneg hp hq
  | mul p q hp hq =>
    exact add_nonneg (add_nonneg (mul_nonneg hp (abs_nonneg _)) (mul_nonneg (abs_nonneg _) hq))
      (mul_nonneg (mul_nonneg hp hq) hρ)
  | neg p hp => exact hp
  | smul r p hp => exact mul_nonneg (abs_nonneg r) hp

/-- Centre-anchored difference bound of `p` at the rational centre `c`, for displacements of norm at
most `ρ`, in an algebra whose unit has norm at most `u`: the centre values of a product are read
as `|evalQ q c| * u`. -/
def anchoredBoundU (c : Fin L → ℚ) (ρ u : ℚ) : CompPoly L → ℚ
  | .C _ => 0
  | .X _ => 1
  | .add p q => anchoredBoundU c ρ u p + anchoredBoundU c ρ u q
  | .sub p q => anchoredBoundU c ρ u p + anchoredBoundU c ρ u q
  | .mul p q => anchoredBoundU c ρ u p * (|evalQ q c| * u) +
      |evalQ p c| * u * anchoredBoundU c ρ u q + anchoredBoundU c ρ u p * anchoredBoundU c ρ u q * ρ
  | .neg p => anchoredBoundU c ρ u p
  | .smul r p => |r| * anchoredBoundU c ρ u p

/-- At `u = 1` the unit-norm anchored bound is `anchoredBound`. -/
theorem anchoredBoundU_one (c : Fin L → ℚ) (ρ : ℚ) (p : CompPoly L) :
    anchoredBoundU c ρ 1 p = anchoredBound c ρ p := by
  induction p with
  | C _ => rfl
  | X _ => rfl
  | add p q hp hq => simp only [anchoredBoundU, anchoredBound, hp, hq]
  | sub p q hp hq => simp only [anchoredBoundU, anchoredBound, hp, hq]
  | mul p q hp hq => simp only [anchoredBoundU, anchoredBound, hp, hq, mul_one]
  | neg p hp => simp only [anchoredBoundU, anchoredBound, hp]
  | smul r p hp => simp only [anchoredBoundU, anchoredBound, hp]

theorem anchoredBoundU_nonneg (c : Fin L → ℚ) {ρ u : ℚ} (hρ : 0 ≤ ρ) (hu : 0 ≤ u)
    (p : CompPoly L) : 0 ≤ anchoredBoundU c ρ u p := by
  induction p with
  | C _ => exact le_rfl
  | X _ => exact zero_le_one
  | add p q hp hq => exact add_nonneg hp hq
  | sub p q hp hq => exact add_nonneg hp hq
  | mul p q hp hq =>
    exact add_nonneg (add_nonneg (mul_nonneg hp (mul_nonneg (abs_nonneg _) hu))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hu) hq)) (mul_nonneg (mul_nonneg hp hq) hρ)
  | neg p hp => exact hp
  | smul r p hp => exact mul_nonneg (abs_nonneg r) hp

section UnitNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The norm of an embedded rational in a normed real algebra with `‖1‖ ≤ u`. -/
theorem norm_ratMap_le {u : ℝ} (hu : ‖(1 : A)‖ ≤ u) (q : ℚ) :
    ‖ratMap A q‖ ≤ |(q : ℝ)| * u := by
  rw [ratMap_apply, norm_algebraMap, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

/-- The anchored difference bound in an algebra with `‖1‖ ≤ u`:
`‖p(c + v) - p(c)‖ ≤ anchoredBoundU c ρ u p · ‖v‖` for `‖v‖ ≤ ρ`. -/
theorem norm_evalBanach_add_sub_le_of_norm_one_le (p : CompPoly L) (c : Fin L → ℚ) (ρ u : ℚ)
    (v : Fin L → A) (hu : ‖(1 : A)‖ ≤ u) (hv : ‖v‖ ≤ ρ) :
    ‖p.evalBanach (fun i => ratMap A (c i) + v i) -
        p.evalBanach (fun i => ratMap A (c i))‖ ≤
      (anchoredBoundU c ρ u p : ℝ) * ‖v‖ := by
  have hρ : (0 : ℚ) ≤ ρ := by exact_mod_cast (norm_nonneg v).trans hv
  have hu0 : (0 : ℚ) ≤ u := by exact_mod_cast (norm_nonneg _).trans hu
  induction p with
  | C r => simp [CompPoly.evalBanach, anchoredBoundU]
  | X i => simpa [CompPoly.evalBanach, anchoredBoundU] using norm_le_pi_norm v i
  | add p q ihp ihq =>
    simp only [CompPoly.evalBanach, anchoredBoundU, Rat.cast_add]
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
    simp only [CompPoly.evalBanach, anchoredBoundU, Rat.cast_add]
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
    simp only [CompPoly.evalBanach, anchoredBoundU]
    have hP₀ : ‖p.evalBanach (fun i => ratMap A (c i))‖ ≤ |((evalQ p c : ℚ) : ℝ)| * u := by
      rw [evalBanach_ratMap]; exact norm_ratMap_le hu _
    have hQ₀ : ‖q.evalBanach (fun i => ratMap A (c i))‖ ≤ |((evalQ q c : ℚ) : ℝ)| * u := by
      rw [evalBanach_ratMap]; exact norm_ratMap_le hu _
    set P := p.evalBanach (fun i => ratMap A (c i) + v i)
    set P₀ := p.evalBanach (fun i => ratMap A (c i))
    set Q := q.evalBanach (fun i => ratMap A (c i) + v i)
    set Q₀ := q.evalBanach (fun i => ratMap A (c i))
    have hAp : (0 : ℝ) ≤ anchoredBoundU c ρ u p := by
      exact_mod_cast anchoredBoundU_nonneg c hρ hu0 p
    have hAq : (0 : ℝ) ≤ anchoredBoundU c ρ u q := by
      exact_mod_cast anchoredBoundU_nonneg c hρ hu0 q
    have hv' : ‖v‖ ≤ (ρ : ℝ) := hv
    have hsplit : P * Q - P₀ * Q₀ = (P - P₀) * (Q - Q₀) + (P - P₀) * Q₀ + P₀ * (Q - Q₀) := by
      ring
    rw [hsplit]
    have h1 : ‖(P - P₀) * (Q - Q₀)‖ ≤
        (anchoredBoundU c ρ u p : ℝ) * ‖v‖ * ((anchoredBoundU c ρ u q : ℝ) * ‖v‖) :=
      (norm_mul_le _ _).trans (mul_le_mul ihp ihq (norm_nonneg _)
        (mul_nonneg hAp (norm_nonneg _)))
    have h2 : ‖(P - P₀) * Q₀‖ ≤
        (anchoredBoundU c ρ u p : ℝ) * ‖v‖ * (|((evalQ q c : ℚ) : ℝ)| * u) :=
      (norm_mul_le _ _).trans (mul_le_mul ihp hQ₀ (norm_nonneg _)
        (mul_nonneg hAp (norm_nonneg _)))
    have h3 : ‖P₀ * (Q - Q₀)‖ ≤
        |((evalQ p c : ℚ) : ℝ)| * u * ((anchoredBoundU c ρ u q : ℝ) * ‖v‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hP₀ ihq (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (by exact_mod_cast hu0)))
    have h4 : (anchoredBoundU c ρ u p : ℝ) * ‖v‖ * ((anchoredBoundU c ρ u q : ℝ) * ‖v‖) ≤
        (anchoredBoundU c ρ u p : ℝ) * (anchoredBoundU c ρ u q : ℝ) * ρ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hv'
        (mul_nonneg (mul_nonneg hAp hAq) (norm_nonneg v))
      nlinarith [this]
    push_cast
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    nlinarith [h1, h2, h3, h4]
  | neg p ih =>
    simp only [CompPoly.evalBanach, anchoredBoundU]
    rw [neg_sub_neg, norm_sub_rev]
    exact ih
  | smul r p ih =>
    simp only [CompPoly.evalBanach, anchoredBoundU, Rat.cast_mul, Rat.cast_abs]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

/-- Anchored difference bound at a point `x` of the ball around the rational centre `c`, in an
algebra with `‖1‖ ≤ u`. -/
theorem norm_evalBanach_sub_center_le_of_norm_one_le (p : CompPoly L) (c : Fin L → ℚ)
    (ρ u : ℚ) (x : Fin L → A) (hu : ‖(1 : A)‖ ≤ u) (hx : ‖x - fun i => ratMap A (c i)‖ ≤ ρ) :
    ‖p.evalBanach x - p.evalBanach (fun i => ratMap A (c i))‖ ≤
      (anchoredBoundU c ρ u p : ℝ) * ‖x - fun i => ratMap A (c i)‖ := by
  have h := norm_evalBanach_add_sub_le_of_norm_one_le p c ρ u _ hu hx
  have hx' : (fun i => ratMap A (c i) + (x - fun i => ratMap A (c i)) i) = x :=
    funext fun i => by simp
  rwa [hx'] at h

end UnitNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [NormOneClass A]

theorem norm_evalBanach_center (p : CompPoly L) (c : Fin L → ℚ) :
    ‖p.evalBanach (fun i => ratMap A (c i))‖ = |((evalQ p c : ℚ) : ℝ)| := by
  rw [evalBanach_ratMap, norm_ratMap]

theorem norm_evalBanach_add_sub_le (p : CompPoly L) (c : Fin L → ℚ) (ρ : ℚ)
    (u : Fin L → A) (hu : ‖u‖ ≤ ρ) :
    ‖p.evalBanach (fun i => ratMap A (c i) + u i) -
        p.evalBanach (fun i => ratMap A (c i))‖ ≤
      (anchoredBound c ρ p : ℝ) * ‖u‖ := by
  rw [← anchoredBoundU_one]
  exact norm_evalBanach_add_sub_le_of_norm_one_le p c ρ 1 u (by rw [norm_one, Rat.cast_one]) hu

/-- Anchored difference bound at a point `x` of the ball around the rational centre `c`. -/
theorem norm_evalBanach_sub_center_le (p : CompPoly L) (c : Fin L → ℚ) (ρ : ℚ)
    (x : Fin L → A) (hx : ‖x - fun i => ratMap A (c i)‖ ≤ ρ) :
    ‖p.evalBanach x - p.evalBanach (fun i => ratMap A (c i))‖ ≤
      (anchoredBound c ρ p : ℝ) * ‖x - fun i => ratMap A (c i)‖ := by
  have h := norm_evalBanach_add_sub_le p c ρ _ hx
  have hx' : (fun i => ratMap A (c i) + (x - fun i => ratMap A (c i)) i) = x :=
    funext fun i => by simp
  rwa [hx'] at h

end Anchored

section Univariate

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Ball Lipschitz bound of a univariate evaluation from the unit-norm syntactic constant, in an
algebra with `‖1‖ ≤ u`. General in `P`, `𝔸`, `R`, `u`. -/
theorem norm_evalBanach_one_sub_le_of_norm_one_le (P : CompPoly 1) (x y : 𝔸) (R : ℝ) {u : ℝ}
    (hu : ‖(1 : 𝔸)‖ ≤ u) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖P.evalBanach (fun _ => x) - P.evalBanach (fun _ => y)‖ ≤
      P.lipschitzBoundU u (fun _ => R) * ‖x - y‖ := by
  have h := CompPoly.norm_evalBanach_sub_le_of_norm_one_le P (fun _ : Fin 1 => x) (fun _ => y)
    (fun _ => R) hu (fun _ => hx) (fun _ => hy)
  have hn : ‖(fun _ : Fin 1 => x) - (fun _ => y)‖ = ‖x - y‖ :=
    pi_norm_const (ι := Fin 1) (x - y)
  rwa [hn] at h

/-- Ball Lipschitz bound of a univariate evaluation from the syntactic constant.
General in `P`, `𝔸`, `R`. -/
theorem norm_evalBanach_one_sub_le [NormOneClass 𝔸] (P : CompPoly 1) (x y : 𝔸) (R : ℝ)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖P.evalBanach (fun _ => x) - P.evalBanach (fun _ => y)‖ ≤
      P.lipschitzBound (fun _ => R) * ‖x - y‖ := by
  rw [← lipschitzBoundU_one]
  exact norm_evalBanach_one_sub_le_of_norm_one_le P x y R norm_one.le hx hy

end Univariate

section VectorField

open Metric

/-- A scalar polynomial map `(Fin L → ℝ) → ℝ` (one component of a vector field) is Lipschitz
on the closed ball of radius `R` with any constant `K ≥ lipschitzBound p (fun _ => R)`. -/
theorem lipschitzOnWith_evalBanach (p : CompPoly L) (R : ℝ) {K : NNReal}
    (hK : p.lipschitzBound (fun _ => R) ≤ (K : ℝ)) :
    LipschitzOnWith K (fun u : Fin L → ℝ => p.evalBanach u) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  have hbound : ∀ w ∈ closedBall (0 : Fin L → ℝ) R, ∀ l : Fin L, ‖w l‖ ≤ R := by
    intro w hw l
    have h := mem_closedBall.mp hw
    rw [dist_zero_right] at h
    exact (norm_le_pi_norm w l).trans h
  rw [dist_eq_norm, dist_eq_norm]
  exact (norm_evalBanach_sub_le p u v (fun _ => R) (hbound u hu) (hbound v hv)).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-- A polynomial system on `Fin L → ℝ` is Lipschitz on the closed ball of radius `R` with
any constant dominating every component's syntactic constant. -/
theorem lipschitzOnWith_evalBanach_pi {L' : ℕ} (f : Fin L' → CompPoly L) (R : ℝ)
    {K : NNReal} (hK : ∀ l, (f l).lipschitzBound (fun _ => R) ≤ (K : ℝ)) :
    LipschitzOnWith K (fun u : Fin L → ℝ => fun l => (f l).evalBanach u) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  rw [dist_pi_le_iff (by positivity)]
  intro l
  exact (lipschitzOnWith_evalBanach (f l) R (hK l)).dist_le_mul u hu v hv

end VectorField

end MvPolyBridge.CompPoly
