import RadiiPolynomial.Algebra.Polynomial.Legendre.Basic
import Mathlib.Algebra.Module.Rat

/-!
# Mapping the Bonnet recurrence
-/

namespace RadiiPolynomial.Legendre

/-- The Legendre recurrence commutes with unital ring maps. Rational scaling
is preserved automatically, even for noncommutative rings. -/
theorem map_evalRecurrence {A B F : Type*} [Ring A] [Ring B] [Module ℚ A] [Module ℚ B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (x : A) (n : ℕ) :
    f (evalRecurrence x n) = evalRecurrence (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_one f
  | one => rfl
  | more n ih ih' =>
    rw [evalRecurrence, evalRecurrence, map_rat_smul, map_sub, map_rat_smul, map_rat_smul,
      map_mul, ih, ih']

end RadiiPolynomial.Legendre
