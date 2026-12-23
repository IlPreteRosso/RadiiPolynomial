import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Exact finite evaluation of computable polynomials

For an additive commutative monoid `M` of indices with decidable equality and a commutative ring
`R` with a ring homomorphism `ι : ℚ →+* R`, the value of `p : CompPoly L` at finitely supported
coefficient families `x : Fin L → (M →₀ R)` is its value in the monoid algebra
`AddMonoidAlgebra R M`: constants through `ι`, variables `x i`, the ring operations of the monoid
algebra. This module computes that value exactly on a computable presentation and proves it
correct.

* **The presentation** `FinCoeff M R`: a list of atoms `(index, coefficient)` whose meaning is the
  SUM of its atoms (`toAddMonoidAlgebra`). An index may occur several times; no condition is
  needed for soundness. Addition concatenates, negation and scaling act on the coefficients, and
  the product inserts every pairwise atom `(i + j, c d)` into a list with one atom per index
  (`addAtom`, `mulAtom`). The computed coefficient `coeff` sums the atoms of an index
  (`coeff_toAddMonoidAlgebra`), is zero off the indices of the list (`coeff_eq_zero_of_notMem`)
  and is linear in the scalar (`coeff_smul`). A support list `s` with
  a coefficient function `f` is sound when `s` is duplicate-free and `f` vanishes off `s`
  (`coeff_ofFun_of_notMem`).
* **The interpretation** commutes with zero, addition, negation, subtraction, multiplication,
  the unit, the constants and scalar multiplication (`toAddMonoidAlgebra_add`, …). Over an
  additive commutative group of indices, the coefficient of a product is the finite convolution
  sum over any set containing the support of the left factor
  (`coeff_mul_eq_sum_of_support_subset`).
* **Exact finite evaluation** `CompPoly.evalFin p ι x`, with the correctness theorem
  `toAddMonoidAlgebra_evalFin` (the value of `p.toMvPoly` under `MvPolynomial.eval₂` at
  `single 0 ∘ ι`, the evaluator of the syntax for an arbitrary commutative ring target) and its
  coefficient form `coeff_evalFin`.
* **The Gaussian rationals** `GaussianRat = QuadraticAlgebra ℚ (-1) 0`, a computable commutative
  ring with decidable equality: the componentwise product formulas `re_mul`, `im_mul` and the
  embedding `toComplex` into `ℂ` at `i`.

Coefficient evaluation of inputs with infinite support, coefficient by coefficient
(`evalCoeffSeq`), is a separate interpreter and is not replaced by `evalFin`.
-/

open scoped BigOperators

namespace MvPolyBridge

/-- Finitely supported coefficient data on an index monoid `M` with coefficients in `R`, presented
as a list of atoms `(index, coefficient)`; the element it stands for is the SUM of its atoms. -/
structure FinCoeff (M R : Type*) where
  /-- The atoms `(m, c)`; an index may occur several times, and its coefficient is the sum. -/
  atoms : List (M × R)

namespace FinCoeff

variable {M R : Type*}

section Operations

/-- The empty sum. -/
instance : Zero (FinCoeff M R) := ⟨⟨[]⟩⟩

/-- The empty sum has no atoms. -/
@[simp] theorem atoms_zero : (0 : FinCoeff M R).atoms = [] := rfl

/-- The sum: the concatenation of the atom lists. -/
instance : Add (FinCoeff M R) := ⟨fun a b => ⟨a.atoms ++ b.atoms⟩⟩

/-- The negation of every coefficient. -/
instance [Neg R] : Neg (FinCoeff M R) := ⟨fun a => ⟨a.atoms.map fun p => (p.1, -p.2)⟩⟩

/-- The difference `a + (-b)`. -/
instance [Neg R] : Sub (FinCoeff M R) := ⟨fun a b => a + -b⟩

/-- The scalar multiple `c a`, coefficient by coefficient. -/
instance [Mul R] : SMul R (FinCoeff M R) := ⟨fun c a => ⟨a.atoms.map fun p => (p.1, c * p.2)⟩⟩

/-- The element `c` at the index `0`. -/
def const [Zero M] (c : R) : FinCoeff M R := ⟨[(0, c)]⟩

/-- The unit: `1` at the index `0`. -/
instance [Zero M] [One R] : One (FinCoeff M R) := ⟨const 1⟩

/-- Insertion of the atom `(m, c)` into an atom list: added to the first atom of index `m`, or
appended when no atom has index `m`. -/
def addAtom [DecidableEq M] [Add R] (m : M) (c : R) : List (M × R) → List (M × R)
  | [] => [(m, c)]
  | p :: l => if p.1 = m then (p.1, p.2 + c) :: l else p :: addAtom m c l

/-- The atoms `(i + j, c d)` of the atom `(i, c)` against the atoms `(j, d)` of `l`, inserted
into `acc`. -/
def mulAtom [DecidableEq M] [Add M] [Add R] [Mul R] (p : M × R) (l acc : List (M × R)) :
    List (M × R) :=
  l.foldl (fun acc q => addAtom (p.1 + q.1) (p.2 * q.2) acc) acc

/-- The product: every pair of atoms `(i, c)`, `(j, d)` contributes `(i + j, c d)`, inserted into
a collected list (one atom per index). -/
instance [DecidableEq M] [Add M] [Add R] [Mul R] : Mul (FinCoeff M R) :=
  ⟨fun a b => ⟨a.atoms.foldl (fun acc p => mulAtom p b.atoms acc) []⟩⟩

/-- The presentation by a support list `s` and a coefficient function `f`: one atom `(m, f m)`
per entry `m` of `s`. -/
def ofFun (s : List M) (f : M → R) : FinCoeff M R := ⟨s.map fun m => (m, f m)⟩

/-- The coefficient at `n`: the sum of the coefficients of the atoms of index `n`. -/
def coeff [DecidableEq M] [Zero R] [Add R] (a : FinCoeff M R) (n : M) : R :=
  a.atoms.foldr (fun p acc => if p.1 = n then p.2 + acc else acc) 0

/-- **Off the indices of the list the coefficient is zero**: no atom of index `n` occurs, so the
sum defining `a.coeff n` is empty. No law of `0` and `+` on `R` is used. -/
theorem coeff_eq_zero_of_notMem [DecidableEq M] [Zero R] [Add R] {a : FinCoeff M R} {n : M}
    (h : n ∉ a.atoms.map Prod.fst) : a.coeff n = 0 := by
  obtain ⟨l⟩ := a
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    exact (ite_eq_right (Ne.symm h.1)).trans (ih h.2)

/-- The coefficients of a duplicate-free support list `s`: `ofFun s f` has the coefficient `f n`
at each entry `n` of `s` and `0` elsewhere. -/
theorem coeff_ofFun [DecidableEq M] [AddZeroClass R] {s : List M} (hs : s.Nodup) (f : M → R)
    (n : M) : (ofFun s f).coeff n = if n ∈ s then f n else 0 := by
  induction s with
  | nil => simp only [ofFun, coeff, List.map_nil, List.foldr_nil, List.not_mem_nil, ite_false]
  | cons m s ih =>
    rw [List.nodup_cons] at hs
    have h := ih hs.2
    simp only [ofFun, coeff, List.map_cons, List.foldr_cons] at h ⊢
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      simp only [hs.1, ite_false, add_zero, List.mem_cons, true_or, ite_true]
    · simp only [hmn, ite_false, List.mem_cons, Ne.symm hmn, false_or]

/-- **The support-list presentation is sound** under the two conditions: the support list `s` is
duplicate-free and `f` vanishes off `s`. -/
theorem coeff_ofFun_of_notMem [DecidableEq M] [AddZeroClass R] {s : List M} (hs : s.Nodup)
    {f : M → R} (hf : ∀ n ∉ s, f n = 0) (n : M) : (ofFun s f).coeff n = f n := by
  rw [coeff_ofFun hs]
  split_ifs with h
  · rfl
  · exact (hf n h).symm

/-- The coefficients of a scalar multiple: `(c • a).coeff n = c * a.coeff n`. -/
theorem coeff_smul [DecidableEq M] [NonUnitalNonAssocSemiring R] (c : R) (a : FinCoeff M R)
    (n : M) : (c • a).coeff n = c * a.coeff n := by
  obtain ⟨l⟩ := a
  change coeff ⟨l.map fun p => (p.1, c * p.2)⟩ n = c * coeff ⟨l⟩ n
  induction l with
  | nil => exact (mul_zero c).symm
  | cons p l ih =>
    simp only [coeff, List.map_cons, List.foldr_cons] at ih ⊢
    split_ifs
    · rw [ih, mul_add]
    · exact ih

end Operations

/-! ### The interpretation in the monoid algebra -/

section Interpretation

open AddMonoidAlgebra

section Semiring

variable [Semiring R]

/-- **The interpretation** of an atom list in the monoid algebra: the sum of its atoms. -/
noncomputable def toAddMonoidAlgebra (a : FinCoeff M R) : AddMonoidAlgebra R M :=
  (a.atoms.map fun p => single p.1 p.2).sum

theorem toAddMonoidAlgebra_mk (l : List (M × R)) :
    toAddMonoidAlgebra ⟨l⟩ = (l.map fun p => single p.1 p.2).sum := rfl

theorem toAddMonoidAlgebra_cons (p : M × R) (l : List (M × R)) :
    toAddMonoidAlgebra ⟨p :: l⟩ = single p.1 p.2 + toAddMonoidAlgebra ⟨l⟩ := by
  rw [toAddMonoidAlgebra_mk, List.map_cons, List.sum_cons]
  rfl

@[simp] theorem toAddMonoidAlgebra_zero : toAddMonoidAlgebra (0 : FinCoeff M R) = 0 := rfl

@[simp] theorem toAddMonoidAlgebra_add (a b : FinCoeff M R) :
    toAddMonoidAlgebra (a + b) = toAddMonoidAlgebra a + toAddMonoidAlgebra b := by
  change ((a.atoms ++ b.atoms).map _).sum = _
  rw [List.map_append, List.sum_append]
  rfl

@[simp] theorem toAddMonoidAlgebra_smul (c : R) (a : FinCoeff M R) :
    toAddMonoidAlgebra (c • a) = c • toAddMonoidAlgebra a := by
  change ((a.atoms.map _).map _).sum = _
  rw [toAddMonoidAlgebra, List.smul_sum, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => (smul_single' c p.1 p.2).symm)

/-- Scalar multiplication is multiplication by the monomial `c` at `0`. -/
theorem toAddMonoidAlgebra_smul_eq_mul [AddZeroClass M] (c : R) (a : FinCoeff M R) :
    toAddMonoidAlgebra (c • a) = single 0 c * toAddMonoidAlgebra a := by
  obtain ⟨l⟩ := a
  change toAddMonoidAlgebra ⟨l.map _⟩ = _
  induction l with
  | nil => exact (mul_zero _).symm
  | cons p l ih => rw [List.map_cons, toAddMonoidAlgebra_cons, toAddMonoidAlgebra_cons, ih,
      mul_add, single_mul_single, zero_add]

@[simp] theorem toAddMonoidAlgebra_const [Zero M] (c : R) :
    toAddMonoidAlgebra (const c : FinCoeff M R) = single 0 c := by
  rw [const, toAddMonoidAlgebra_mk, List.map_singleton, List.sum_singleton]

@[simp] theorem toAddMonoidAlgebra_one [Zero M] :
    toAddMonoidAlgebra (1 : FinCoeff M R) = 1 :=
  (toAddMonoidAlgebra_const 1).trans one_def.symm

/-- Insertion of an atom adds its monomial. -/
theorem toAddMonoidAlgebra_addAtom [DecidableEq M] (m : M) (c : R) (l : List (M × R)) :
    toAddMonoidAlgebra ⟨addAtom m c l⟩ = toAddMonoidAlgebra ⟨l⟩ + single m c := by
  induction l with
  | nil => rw [addAtom, toAddMonoidAlgebra_cons, toAddMonoidAlgebra_mk, List.map_nil,
      List.sum_nil, add_zero, zero_add]
  | cons p l ih =>
    rw [addAtom]
    split_ifs with h
    · rw [toAddMonoidAlgebra_cons, toAddMonoidAlgebra_cons, single_add, h, add_right_comm]
    · rw [toAddMonoidAlgebra_cons, toAddMonoidAlgebra_cons, ih, add_assoc]

theorem toAddMonoidAlgebra_mulAtom [DecidableEq M] [Add M] (p : M × R) (l acc : List (M × R)) :
    toAddMonoidAlgebra ⟨mulAtom p l acc⟩ =
      toAddMonoidAlgebra ⟨acc⟩ + single p.1 p.2 * toAddMonoidAlgebra ⟨l⟩ := by
  induction l generalizing acc with
  | nil => rw [mulAtom, List.foldl_nil, toAddMonoidAlgebra_mk [], List.map_nil, List.sum_nil,
      mul_zero, add_zero]
  | cons q l ih =>
    rw [mulAtom, List.foldl_cons, ← mulAtom, ih, toAddMonoidAlgebra_addAtom,
      toAddMonoidAlgebra_cons, mul_add, single_mul_single, add_assoc]

@[simp] theorem toAddMonoidAlgebra_mul [DecidableEq M] [Add M] (a b : FinCoeff M R) :
    toAddMonoidAlgebra (a * b) = toAddMonoidAlgebra a * toAddMonoidAlgebra b := by
  change toAddMonoidAlgebra ⟨a.atoms.foldl (fun acc p => mulAtom p b.atoms acc) []⟩ = _
  suffices h : ∀ (l acc : List (M × R)),
      toAddMonoidAlgebra ⟨l.foldl (fun acc p => mulAtom p b.atoms acc) acc⟩ =
        toAddMonoidAlgebra ⟨acc⟩ + toAddMonoidAlgebra ⟨l⟩ * toAddMonoidAlgebra b by
    rw [h, toAddMonoidAlgebra_mk [], List.map_nil, List.sum_nil, zero_add]
  intro l
  induction l with
  | nil => intro acc; rw [List.foldl_nil, toAddMonoidAlgebra_mk [], List.map_nil, List.sum_nil,
      zero_mul, add_zero]
  | cons p l ih =>
    intro acc
    rw [List.foldl_cons, ih, toAddMonoidAlgebra_mulAtom, toAddMonoidAlgebra_cons, add_mul,
      add_assoc]

/-- **The coefficients of the interpretation** are the computed coefficients (any atom list,
repeated indices summed). -/
theorem coeff_toAddMonoidAlgebra [DecidableEq M] (a : FinCoeff M R) (n : M) :
    (toAddMonoidAlgebra a).coeff n = a.coeff n := by
  obtain ⟨l⟩ := a
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [toAddMonoidAlgebra_cons, coeff_add, Finsupp.add_apply, ih, coeff_single,
      Finsupp.single_apply]
    simp only [coeff, List.foldr_cons]
    split_ifs <;> simp only [zero_add]

end Semiring

section Ring

variable [Ring R]

@[simp] theorem toAddMonoidAlgebra_neg (a : FinCoeff M R) :
    toAddMonoidAlgebra (-a) = -toAddMonoidAlgebra a := by
  obtain ⟨l⟩ := a
  change toAddMonoidAlgebra ⟨l.map _⟩ = _
  induction l with
  | nil => exact neg_zero.symm
  | cons p l ih => rw [List.map_cons, toAddMonoidAlgebra_cons, toAddMonoidAlgebra_cons, ih,
      single_neg, neg_add]

@[simp] theorem toAddMonoidAlgebra_sub (a b : FinCoeff M R) :
    toAddMonoidAlgebra (a - b) = toAddMonoidAlgebra a - toAddMonoidAlgebra b := by
  change toAddMonoidAlgebra (a + -b) = _
  rw [toAddMonoidAlgebra_add, toAddMonoidAlgebra_neg, sub_eq_add_neg]

end Ring

end Interpretation

end FinCoeff

/-- **The coefficients of a product** in the monoid algebra of an additive commutative group, as a
finite sum over any set `s` containing the support of the left factor:
`(a * b).coeff n = ∑ k ∈ s, a.coeff k * b.coeff (n − k)`. -/
theorem coeff_mul_eq_sum_of_support_subset {M R : Type*} [AddCommGroup M] [Semiring R]
    (a b : AddMonoidAlgebra R M) {s : Finset M} (hs : a.coeff.support ⊆ s) (n : M) :
    (a * b).coeff n = ∑ k ∈ s, a.coeff k * b.coeff (n - k) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  exact (Finsupp.sum_of_support_subset a.coeff hs (fun h r => r * b.coeff (-h + n))
    fun k _ => zero_mul _).trans (Finset.sum_congr rfl fun k _ => by rw [neg_add_eq_sub])

/-! ### Exact finite evaluation of the syntax -/

namespace CompPoly

variable {L : ℕ}

variable {M R : Type*}

/-- **Exact finite evaluation**: the value of `p` at finitely supported coefficient data
`x : Fin L → FinCoeff M R`, the rational constants entering through `ι : ℚ →+* R`. -/
def evalFin [Zero M] [Add M] [DecidableEq M] [NonAssocRing R] (p : CompPoly L) (ι : ℚ →+* R)
    (x : Fin L → FinCoeff M R) : FinCoeff M R :=
  match p with
  | .C r => FinCoeff.const (ι r)
  | .X i => x i
  | .add p q => p.evalFin ι x + q.evalFin ι x
  | .sub p q => p.evalFin ι x - q.evalFin ι x
  | .mul p q => p.evalFin ι x * q.evalFin ι x
  | .neg p => -p.evalFin ι x
  | .smul r p => ι r • p.evalFin ι x

open AddMonoidAlgebra FinCoeff

section Correctness

variable [AddCommMonoid M] [DecidableEq M] [CommRing R]

/-- **Correctness of exact finite evaluation**: the interpretation of `evalFin p ι x` in the monoid
algebra `R[M]` is the value of the polynomial `p.toMvPoly` at the interpretations of the inputs,
the rationals embedded by `single 0 ∘ ι`. -/
theorem toAddMonoidAlgebra_evalFin (p : CompPoly L) (ι : ℚ →+* R) (x : Fin L → FinCoeff M R) :
    (p.evalFin ι x).toAddMonoidAlgebra =
      MvPolynomial.eval₂ (singleZeroRingHom.comp ι) (fun i => (x i).toAddMonoidAlgebra)
        p.toMvPoly := by
  induction p with
  | C r => rw [evalFin, toMvPoly, MvPolynomial.eval₂_C, toAddMonoidAlgebra_const]; rfl
  | X i => rw [evalFin, toMvPoly, MvPolynomial.eval₂_X]
  | add p q ihp ihq => rw [evalFin, toMvPoly, toAddMonoidAlgebra_add, MvPolynomial.eval₂_add,
      ihp, ihq]
  | sub p q ihp ihq => rw [evalFin, toMvPoly, toAddMonoidAlgebra_sub, MvPolynomial.eval₂_sub,
      ihp, ihq]
  | mul p q ihp ihq => rw [evalFin, toMvPoly, toAddMonoidAlgebra_mul, MvPolynomial.eval₂_mul,
      ihp, ihq]
  | neg p ih => rw [evalFin, toMvPoly, toAddMonoidAlgebra_neg, MvPolynomial.eval₂_neg, ih]
  | smul r p ih => rw [evalFin, toMvPoly, toAddMonoidAlgebra_smul_eq_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, ih]; rfl

/-- The coefficients of exact finite evaluation are the coefficients of the value of
`p.toMvPoly` in the monoid algebra. -/
theorem coeff_evalFin (p : CompPoly L) (ι : ℚ →+* R) (x : Fin L → FinCoeff M R) (n : M) :
    (p.evalFin ι x).coeff n =
      (MvPolynomial.eval₂ (singleZeroRingHom.comp ι) (fun i => (x i).toAddMonoidAlgebra)
        p.toMvPoly).coeff n := by
  rw [← toAddMonoidAlgebra_evalFin, coeff_toAddMonoidAlgebra]

end Correctness

end CompPoly

/-! ### The Gaussian rationals -/

/-- The Gaussian rationals `ℚ(i)`: the quadratic algebra `ℚ[ω]` with `ω² = −1`. -/
abbrev GaussianRat : Type := QuadraticAlgebra ℚ (-1) 0

namespace GaussianRat

/-- The real part of a product. -/
theorem re_mul (z w : GaussianRat) : (z * w).re = z.re * w.re - z.im * w.im := by
  rw [QuadraticAlgebra.re_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg]

/-- The imaginary part of a product. -/
theorem im_mul (z w : GaussianRat) : (z * w).im = z.re * w.im + z.im * w.re := by
  rw [QuadraticAlgebra.im_mul, zero_mul, zero_mul, add_zero]

/-- The embedding of the Gaussian rationals into `ℂ`, `ω ↦ i`. -/
noncomputable def toComplex : GaussianRat →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by
    rw [Complex.I_mul_I, neg_smul, one_smul, zero_smul, add_zero]⟩

theorem toComplex_apply (z : GaussianRat) : toComplex z = z.re + z.im * Complex.I := by
  rw [toComplex, QuadraticAlgebra.lift_apply_apply, Rat.smul_one_eq_cast, Rat.smul_def]

end GaussianRat

/-- **Off the band the coefficient is zero**: finite data whose atoms lie in `[−W, W]` has no
coefficient beyond `W` (`FinCoeff.coeff` over `ℤ` and the Gaussian rationals). -/
theorem FinCoeff.coeff_eq_zero_of_band {a : FinCoeff ℤ GaussianRat} {W : ℕ}
    (hb : ∀ p ∈ a.atoms, |p.1| ≤ (W : ℤ)) {n : ℤ} (hn : (W : ℤ) < |n|) : a.coeff n = 0 := by
  refine coeff_eq_zero_of_notMem fun h => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact not_le.2 hn (hb p hp)

end MvPolyBridge
