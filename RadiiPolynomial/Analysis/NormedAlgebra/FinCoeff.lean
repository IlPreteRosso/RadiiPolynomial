import RadiiPolynomial.Algebra.Polynomial.CompPoly.FiniteOps
import RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis

/-!
# Interpretation of finite monoid-algebra descriptions

A rational atom list is first interpreted in the finite monoid algebra to
collect equal indices. The atom homomorphism out of the index monoid then
determines the exact decoder into the target algebra.
-/

namespace MvPolyBridge.FinCoeff

noncomputable section

open RadiiPolynomial MvPolyBridge.CompPoly

variable {I A : Type*} [AddCommMonoid I]
variable [CommRing A] [Algebra ℝ A]

local instance : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)

private noncomputable def lift (atom : Multiplicative I →* A) :
    AddMonoidAlgebra ℚ I →ₐ[ℚ] A :=
  AddMonoidAlgebra.lift ℚ A I atom

/-- Decode the finite monoid algebra by its atom map and the real scalar
interpretation of the rational coefficients. -/
noncomputable def decode (atom : Multiplicative I →* A) (a : FinCoeff I ℚ) : A :=
  lift atom a.toAddMonoidAlgebra

/-- The monoid-algebra lift gives the exact executable polynomial interpreter. -/
theorem exactDecoder [DecidableEq I] (atom : Multiplicative I →* A) :
    ExactDecoder ops (decode atom) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change lift atom (const (M := I) q).toAddMonoidAlgebra = algebraMap ℝ A (q : ℝ)
    rw [toAddMonoidAlgebra_const, lift, AddMonoidAlgebra.lift_single]
    change ((q : ℝ) • atom 1) = _
    rw [map_one, Algebra.smul_def, mul_one]
  · intro a b
    change lift atom (a + b).toAddMonoidAlgebra = _
    rw [toAddMonoidAlgebra_add, map_add]
    rfl
  · intro a b
    change lift atom (a - b).toAddMonoidAlgebra = _
    rw [toAddMonoidAlgebra_sub, map_sub]
    rfl
  · intro a b
    change lift atom (a * b).toAddMonoidAlgebra = _
    rw [toAddMonoidAlgebra_mul, map_mul]
    rfl
  · intro a
    change lift atom (-a).toAddMonoidAlgebra = _
    rw [toAddMonoidAlgebra_neg, map_neg]
    rfl
  · intro q a
    change lift atom (q • a).toAddMonoidAlgebra = _
    rw [toAddMonoidAlgebra_smul, map_smul]
    rfl

/-- Synthesis of the empty atom list is zero. -/
@[simp] theorem decode_nil (atom : Multiplicative I →* A) :
    decode atom (⟨[]⟩ : FinCoeff I ℚ) = 0 :=
  map_zero (lift atom)

/-- Synthesis of a list with one added atom. -/
theorem decode_cons (atom : Multiplicative I →* A) (x : I × ℚ) (xs : List (I × ℚ)) :
    decode atom ⟨x :: xs⟩ = (x.2 : ℝ) • atom (Multiplicative.ofAdd x.1) + decode atom ⟨xs⟩ := by
  rw [decode, toAddMonoidAlgebra_cons, map_add, lift, AddMonoidAlgebra.lift_single]
  rfl

/-- Read back the synthesis on any finite set containing the nonzero
coefficients. Equal indices are collected before this readback. -/
theorem decode_eq_eval [DecidableEq I] (atom : Multiplicative I →* A) (a : FinCoeff I ℚ) (s : Finset I)
    (hs : ∀ i ∉ s, a.coeff i = 0) :
    decode atom a = FiniteSynthesis.eval (fun i => atom (Multiplicative.ofAdd i)) s a.coeff := by
  have hsub : a.toAddMonoidAlgebra.coeff.support ⊆ s := by
    intro i hi
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hi) (by rw [coeff_toAddMonoidAlgebra, hs i h])
  change lift atom a.toAddMonoidAlgebra = _
  rw [lift, AddMonoidAlgebra.lift_apply,
    Finsupp.sum_of_support_subset _ hsub _ (by simp)]
  simp only [FiniteSynthesis.eval, coeff_toAddMonoidAlgebra]
  rfl

end
end MvPolyBridge.FinCoeff
