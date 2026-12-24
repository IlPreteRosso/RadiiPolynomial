import RadiiPolynomial.Algebra.Polynomial.CompPoly.FiniteOps
import RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis

/-!
# Interpretation of finite monoid-algebra descriptions

A rational atom list is first interpreted in the finite monoid algebra to
collect equal indices. The atom homomorphism out of the index monoid then
determines the exact decoder into the target algebra.

`norm_decode_le` bounds the norm of the decoded element by the weighted mass of the collected
coefficients on a chosen finite set; `norm_decode_le_mass` is its case for the stored indices.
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

/-! ## Norm bounds of the decoded element -/

section Norm

open RadiiPolynomial

/-- The weighted sum of the absolute values of the collected coefficients, over the indices that
occur in the list. -/
def mass {I : Type*} [DecidableEq I] (w : I → ℚ) (a : FinCoeff I ℚ) : ℚ :=
  FiniteSynthesis.mass (a.atoms.map Prod.fst).toFinset w a.coeff

variable {I A : Type*} [AddCommMonoid I] [DecidableEq I] [SeminormedCommRing A] [NormedAlgebra ℝ A]

/-- **Norm bound on a chosen finite set.** Let `s` be a finite set of indices off which the
collected coefficients vanish, and let the weight `w` bound the norms of the atoms on `s`. Then the
norm of the decoded element is at most the sum over `s` of the weighted absolute values of the
collected coefficients. Equal indices are added with their signs before the absolute value is
taken, so the bound is in general smaller than the sum over the stored list. -/
theorem norm_decode_le (atom : Multiplicative I →* A) (a : FinCoeff I ℚ) (s : Finset I)
    (w : I → ℚ) (hs : ∀ i ∉ s, a.coeff i = 0)
    (hw : ∀ i ∈ s, ‖atom (Multiplicative.ofAdd i)‖ ≤ (w i : ℝ)) :
    ‖decode atom a‖ ≤ FiniteSynthesis.mass s w a.coeff :=
  decode_eq_eval atom a s hs ▸ FiniteSynthesis.norm_eval_le _ _ _ _ hw

/-- `norm_decode_le` on the set of the indices that occur in the list. -/
theorem norm_decode_le_mass (atom : Multiplicative I →* A) (a : FinCoeff I ℚ) (w : I → ℚ)
    (hw : ∀ i ∈ a.atoms.map Prod.fst, ‖atom (Multiplicative.ofAdd i)‖ ≤ (w i : ℝ)) :
    ‖decode atom a‖ ≤ a.mass w :=
  norm_decode_le atom a _ w
    (fun _ hi => coeff_eq_zero_of_notMem fun hm => hi (List.mem_toFinset.2 hm))
    fun i hi => hw i (List.mem_toFinset.1 hi)

end Norm

end MvPolyBridge.FinCoeff
