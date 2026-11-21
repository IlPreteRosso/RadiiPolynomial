import RadiiPolynomial.Core.Box
import RadiiPolynomial.Core.Quadratic

/-!
# Terms with slots and the matrix of a polynomial map on a product

Components `ι` and real normed spaces `X i`, `Y i`. A term `t : Term X Y` of arity `d` has a slot
map `slot : Fin d → ι`, an output component `target` and a continuous `d`-linear map `B` on
`X (slot 0) × ⋯ × X (slot (d - 1))` with values in `Y target`; its value at `x` is
`B (x (slot 0), …, x (slot (d - 1)))`. The derivative of the value is the derivative of `B`
composed with the continuous linear selection `x ↦ (x (slot s))_s`, so a direction in the
component `j` enters every slot `s` with `slot s = j`, once in each of them, whether or not `B`
is symmetric (`Term.deriv_apply`).

The majorant `dmaj ρ j = ∑_{slot s = j} ∏_{s' ≠ s} ρ (slot s')` is the partial derivative in
`ρ j` of the monomial `∏ s, ρ (slot s)`. For `‖a i‖ ≤ ρ i` and `x` in the box of centre `a` and
radii `r`, the block `j` of the derivative moves by at most `‖B‖ (dmaj (ρ + r) j - dmaj ρ j)`
(`Term.norm_deriv_sub_comp_single_le`). The proof expands `B` over the sets of slots that carry
the increment (`norm_map_sub_le_prod_sub_prod`). Composed on the output side with a continuous
linear map `P`, the constant is `‖P ∘ B‖`, which can be smaller than `‖P‖ ‖B‖`.

A polynomial map is `blockPolyMap c L ts x = c + L x + ∑ k, (ts k).eval x` for a finite family
`ts : τ → Term X Y`, each value placed in its output component. For an injective `A`, the block
`(i, j)` of `I - A ∘ D x` on the box is at most `E i j + V i j`: `E i j` bounds the block of the
one operator `I - A ∘ D a` at the centre, and `V i j` bounds the block of `A ∘ (D x - D a)`,
either directly, which keeps cancellations between terms (`box_zero_of_blockPoly_variation`), or
from one label `ℓ i k ≥ ‖blk A i (target k) ∘ B_k‖` per term of arity at least two, with
`V i j = ∑ k, ℓ i k (dmaj_k (ρ + r) j - dmaj_k ρ j)` (`box_zero_of_blockPoly`). Terms of arity at
most one have a constant derivative and do not contribute. The box theorem `box_zero` then gives
exactly one zero in the box.

The invariance of the box can be read off the value of the terms instead of their derivative.
With the value majorant `maj ρ = ∏ s, ρ (slot s)`, for `‖a i‖ ≤ ρ i` and `‖h i‖ ≤ r i` the
remainder of a term is bounded by the terms of degree at least two of the expansion of
`maj (ρ + r)` (`Term.norm_eval_add_sub_sub_deriv_le`):
`‖t (a + h) - t a - D t (a) h‖ ≤ ‖B‖ (maj (ρ + r) - maj ρ - ∑ j, dmaj ρ j r j)`,
which is `‖B‖ r_i r_j` for a bilinear term (`Term.maj_add_sub_sub_bilin`) and zero at arity at
most one. The rows `y i + ∑ j, E i j r j + ∑ k, ℓ i k (maj_k (ρ + r) - maj_k ρ -
∑ j, dmaj_k ρ j r j) ≤ r i` make the box invariant under `x ↦ x - A (f x)`
(`mapsTo_newtonLikeMap_blockPoly`); with the contraction `K η < η` at a free weight `η`,
`box_zero_of_mapsTo` gives exactly one zero (`box_zero_of_blockPoly_remainder`). For a quadratic
map this is the factor `1/2` on the second-order term of the invariance rows against
`y + K r ≤ r`.

## Spaces

Calculus and block bounds use normed spaces only, with no algebra structure and no symmetry of
the multilinear maps. The zero theorems add completeness of the `X i`, as `box_zero` does; the
`Y i` are normed only.
-/

noncomputable section

open Finset Function

namespace RadiiPolynomial

/-! ## Multilinear maps on a product of balls -/

section Multilinear

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {E : κ → Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [∀ s, NormedSpace ℝ (E s)] in
private theorem prod_norm_update (m : ∀ s, E s) (s : κ) (v : E s) :
    ∏ s', ‖update m s v s'‖ = ‖v‖ * ∏ s' ∈ univ.erase s, ‖m s'‖ := by
  rw [← sdiff_singleton_eq_erase, ← prod_update_of_mem (mem_univ s)]
  exact prod_congr rfl fun s' _ => apply_update (fun s' (w : E s') => ‖w‖) m s v s'

/-- **Variation of a multilinear map on a product of balls.** If `‖a s‖ ≤ ρ s` and
`‖x s - a s‖ ≤ r s` for every `s`, then `‖f x - f a‖ ≤ ‖f‖ (∏ s, (ρ s + r s) - ∏ s, ρ s)`.
At the same radii Mathlib's `ContinuousMultilinearMap.norm_image_sub_le'` gives the weaker
bound `‖f‖ ∑ s, r s ∏_{s' ≠ s} (ρ s' + r s')`, which counts every set `S` of slots carrying the
increment `|S|` times. -/
theorem norm_map_sub_le_prod_sub_prod (f : ContinuousMultilinearMap ℝ E F) {a x : ∀ s, E s}
    {ρ r : κ → ℝ} (ha : ∀ s, ‖a s‖ ≤ ρ s) (hx : ∀ s, ‖x s - a s‖ ≤ r s) :
    ‖f x - f a‖ ≤ ‖f‖ * (∏ s, (ρ s + r s) - ∏ s, ρ s) := by
  have hr : ∀ s, 0 ≤ r s := fun s => (norm_nonneg _).trans (hx s)
  have hfx : f x - f a = ∑ S ∈ (univ : Finset (Finset κ)).erase ∅, f (S.piecewise (x - a) a) := by
    have h := f.map_add_univ (x - a) a
    rw [sub_add_cancel, ← add_sum_erase _ _ (mem_univ ∅), piecewise_empty] at h
    rw [h, add_sub_cancel_left]
  have hprod : ∏ s, (ρ s + r s) - ∏ s, ρ s =
      ∑ S ∈ (univ : Finset (Finset κ)).erase ∅, (∏ s ∈ S, r s) * ∏ s ∈ Sᶜ, ρ s := by
    have h := Fintype.prod_add r ρ
    rw [← add_sum_erase _ _ (mem_univ ∅), prod_empty, compl_empty, one_mul] at h
    rw [show ∏ s, (ρ s + r s) = ∏ s, (r s + ρ s) from prod_congr rfl fun s _ => add_comm _ _,
      h, add_sub_cancel_left]
  rw [hfx, hprod, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)))
  rw [← prod_mul_prod_compl S]
  refine mul_le_mul (prod_le_prod₀ (fun s _ => norm_nonneg _) fun s hs => ?_)
    (prod_le_prod₀ (fun s _ => norm_nonneg _) fun s hs => ?_)
    (prod_nonneg fun s _ => norm_nonneg _) (prod_nonneg fun s _ => hr s)
  · rw [piecewise_eq_of_mem _ _ _ hs]
    exact hx s
  · rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hs)]
    exact ha s

/-- The variation of a multilinear map with one argument held fixed at `v`. -/
private theorem norm_map_update_sub_le (f : ContinuousMultilinearMap ℝ E F) {a x : ∀ s, E s}
    {ρ r : κ → ℝ} (ha : ∀ s, ‖a s‖ ≤ ρ s) (hx : ∀ s, ‖x s - a s‖ ≤ r s) (s : κ) (v : E s) :
    ‖f (update x s v) - f (update a s v)‖ ≤
      ‖f‖ * ‖v‖ * (∏ s' ∈ univ.erase s, (ρ s' + r s') - ∏ s' ∈ univ.erase s, ρ s') := by
  have ha' : ∀ s', ‖update a s v s'‖ ≤ update ρ s ‖v‖ s' := fun s' => by
    rcases eq_or_ne s' s with rfl | h
    · simp only [update_self, le_refl]
    · simpa only [update_of_ne h] using ha s'
  have hx' : ∀ s', ‖update x s v s' - update a s v s'‖ ≤ update r s 0 s' := fun s' => by
    rcases eq_or_ne s' s with rfl | h
    · simp only [update_self, sub_self, norm_zero, le_refl]
    · simpa only [update_of_ne h] using hx s'
  have h₁ : ∏ s', (update ρ s ‖v‖ s' + update r s 0 s') =
      ‖v‖ * ∏ s' ∈ univ.erase s, (ρ s' + r s') := by
    rw [← sdiff_singleton_eq_erase, ← prod_update_of_mem (mem_univ s)]
    refine prod_congr rfl fun s' _ => ?_
    rcases eq_or_ne s' s with rfl | h
    · simp only [update_self, add_zero]
    · simp only [update_of_ne h]
  have h₀ : ∏ s', update ρ s ‖v‖ s' = ‖v‖ * ∏ s' ∈ univ.erase s, ρ s' := by
    rw [prod_update_of_mem (mem_univ s), sdiff_singleton_eq_erase]
  refine (norm_map_sub_le_prod_sub_prod f ha' hx').trans_eq ?_
  rw [h₁, h₀]
  ring

/-- The value of a multilinear map with one argument replaced by `v`. -/
private theorem norm_map_update_le (f : ContinuousMultilinearMap ℝ E F) {m : ∀ s, E s}
    {ρ : κ → ℝ} (hm : ∀ s, ‖m s‖ ≤ ρ s) (s : κ) (v : E s) :
    ‖f (update m s v)‖ ≤ ‖f‖ * ‖v‖ * ∏ s' ∈ univ.erase s, ρ s' := by
  refine (f.le_opNorm _).trans ?_
  rw [prod_norm_update, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s' _ => hm s')
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [DecidableEq κ] in
/-- A sum over the subsets of `κ`: the empty set, the singletons and the sets of at least two
elements. -/
private theorem sum_finset_eq_add_sum_singleton_add {M : Type*} [AddCommMonoid M]
    (φ : Finset κ → M) :
    ∑ S, φ S = φ ∅ + ∑ s, φ {s} + ∑ S : Finset κ with 2 ≤ S.card, φ S := by
  classical
  rw [← sum_filter_not_add_sum_filter univ (fun S : Finset κ => 2 ≤ S.card)]
  congr 1
  have h : ({S | ¬ 2 ≤ S.card} : Finset (Finset κ)) =
      insert ∅ (univ.map ⟨singleton, singleton_injective⟩) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Embedding.coeFn_mk]
    constructor
    · intro hS
      rcases Nat.lt_or_ge S.card 1 with h0 | h1
      · exact Or.inl (card_eq_zero.1 (by omega))
      · obtain ⟨s, rfl⟩ := card_eq_one.1 (show S.card = 1 by omega)
        exact Or.inr ⟨s, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · simp
      · simp
  rw [h, sum_insert (by simp only [mem_map, mem_univ, true_and, Embedding.coeFn_mk,
    singleton_ne_empty, exists_false, not_false_eq_true]), sum_map]
  rfl

/-- The expansion of `∏ (ρ + r)` without its terms of degree at most one in `r`. -/
private theorem prod_add_sub_sub_sum_eq (ρ r : κ → ℝ) :
    ∏ s, (ρ s + r s) - ∏ s, ρ s - ∑ s, r s * ∏ s' ∈ univ.erase s, ρ s' =
      ∑ S : Finset κ with 2 ≤ S.card, (∏ s ∈ S, r s) * ∏ s ∈ Sᶜ, ρ s := by
  have h := Fintype.prod_add r ρ
  rw [sum_finset_eq_add_sum_singleton_add, prod_empty, compl_empty, one_mul] at h
  simp only [prod_singleton, compl_singleton] at h
  rw [show ∏ s, (ρ s + r s) = ∏ s, (r s + ρ s) from prod_congr rfl fun s _ => add_comm _ _, h]
  ring

/-- **The remainder of a multilinear map on a product of balls.** If `‖a s‖ ≤ ρ s` and
`‖h s‖ ≤ r s` for every `s`, the value at `a + h` minus the value and the derivative at `a` is
at most `‖f‖ (∏ s, (ρ s + r s) - ∏ s, ρ s - ∑ s, r s ∏_{s' ≠ s} ρ s')`: the terms of degree at
least two in `r` of the expansion of `∏ (ρ + r)`. -/
theorem norm_map_add_sub_sub_sum_update_le (f : ContinuousMultilinearMap ℝ E F)
    {a h : ∀ s, E s} {ρ r : κ → ℝ} (ha : ∀ s, ‖a s‖ ≤ ρ s) (hh : ∀ s, ‖h s‖ ≤ r s) :
    ‖f (a + h) - f a - ∑ s, f (update a s (h s))‖ ≤
      ‖f‖ * (∏ s, (ρ s + r s) - ∏ s, ρ s - ∑ s, r s * ∏ s' ∈ univ.erase s, ρ s') := by
  have hr : ∀ s, 0 ≤ r s := fun s => (norm_nonneg _).trans (hh s)
  have hf : f (a + h) - f a - ∑ s, f (update a s (h s)) =
      ∑ S : Finset κ with 2 ≤ S.card, f (S.piecewise h a) := by
    have h₀ := f.map_add_univ h a
    rw [sum_finset_eq_add_sum_singleton_add, piecewise_empty] at h₀
    simp only [piecewise_singleton] at h₀
    rw [add_comm a h, h₀]
    abel
  rw [hf, prod_add_sub_sub_sum_eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)))
  rw [← prod_mul_prod_compl S]
  refine mul_le_mul (prod_le_prod₀ (fun s _ => norm_nonneg _) fun s hs => ?_)
    (prod_le_prod₀ (fun s _ => norm_nonneg _) fun s hs => ?_)
    (prod_nonneg fun s _ => norm_nonneg _) (prod_nonneg fun s _ => hr s)
  · rw [piecewise_eq_of_mem _ _ _ hs]
    exact hh s
  · rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hs)]
    exact ha s

/-- The remainder majorant is nonnegative at nonnegative radii. -/
private theorem prod_add_sub_sub_sum_nonneg {ρ r : κ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hr : ∀ s, 0 ≤ r s) :
    0 ≤ ∏ s, (ρ s + r s) - ∏ s, ρ s - ∑ s, r s * ∏ s' ∈ univ.erase s, ρ s' := by
  rw [prod_add_sub_sub_sum_eq]
  exact sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun s _ => hr s)
    (prod_nonneg fun s _ => hρ s)

end Multilinear

/-! ## Terms -/

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable (X Y) in
/-- A term of arity `d`: a slot map `slot : Fin d → ι`, an output component `target`, and a
continuous `d`-linear map `B` on `X (slot 0) × ⋯ × X (slot (d - 1))` with values in
`Y target`. -/
structure Term where
  /-- The arity. -/
  d : ℕ
  /-- The component from which each slot takes its argument. -/
  slot : Fin d → ι
  /-- The output component. -/
  target : ι
  /-- The multilinear map. -/
  B : ContinuousMultilinearMap ℝ (fun s => X (slot s)) (Y target)

namespace Term

/-- The value `B (x (slot 0), …, x (slot (d - 1)))`. -/
def eval (t : Term X Y) (x : ∀ i, X i) : Y t.target :=
  t.B fun s => x (t.slot s)

/-- The derivative of the value: the derivative of `B` at the selected arguments composed with
the selection `x ↦ (x (slot s))_s`. -/
def deriv (t : Term X Y) (x : ∀ i, X i) : (∀ i, X i) →L[ℝ] Y t.target :=
  (t.B.linearDeriv (Pi.compRightL ℝ X t.slot x)).comp (Pi.compRightL ℝ X t.slot)

/-- The value of a term has the derivative `t.deriv x` at every point. -/
theorem hasFDerivAt [Fintype ι] (t : Term X Y) (x : ∀ i, X i) :
    HasFDerivAt t.eval (t.deriv x) x :=
  (t.B.hasFDerivAt (Pi.compRightL ℝ X t.slot x)).comp x (Pi.compRightL ℝ X t.slot).hasFDerivAt

/-- Each slot receives the increment of its own component. -/
theorem deriv_apply (t : Term X Y) (x h : ∀ i, X i) :
    t.deriv x h = ∑ s, t.B (update (fun s => x (t.slot s)) s (h (t.slot s))) := by
  simp only [deriv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- Composition on the output side commutes with the derivative. -/
theorem comp_deriv (t : Term X Y) (P : Y t.target →L[ℝ] Z) (x : ∀ i, X i) :
    P.comp (t.deriv x) = ((P.compContinuousMultilinearMap t.B).linearDeriv
      (Pi.compRightL ℝ X t.slot x)).comp (Pi.compRightL ℝ X t.slot) := by
  ext h
  simp only [deriv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_sum]

/-- The value bound `‖B (x (slot s))_s‖ ≤ ‖B‖ ∏ s, ρ (slot s)` for `‖x i‖ ≤ ρ i`. -/
theorem norm_eval_le (t : Term X Y) {x : ∀ i, X i} {ρ : ι → ℝ} (hx : ∀ i, ‖x i‖ ≤ ρ i) :
    ‖t.eval x‖ ≤ ‖t.B‖ * ∏ s, ρ (t.slot s) :=
  (t.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hx _) (norm_nonneg _))

/-- The value composed with `P` on the output side: `‖P (t.eval x)‖ ≤ ℓ ∏ s, ρ (slot s)` for
`ℓ ≥ ‖P ∘ B‖`. -/
theorem norm_comp_eval_le (t : Term X Y) (P : Y t.target →L[ℝ] Z) {ℓ : ℝ}
    (hℓ : ‖P.compContinuousMultilinearMap t.B‖ ≤ ℓ) {x : ∀ i, X i} {ρ : ι → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ ρ i) : ‖P (t.eval x)‖ ≤ ℓ * ∏ s, ρ (t.slot s) := by
  rw [show P (t.eval x) = P.compContinuousMultilinearMap t.B (fun s => x (t.slot s)) from rfl]
  exact ((P.compContinuousMultilinearMap t.B).le_opNorm _).trans (mul_le_mul hℓ
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hx _)
    (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hℓ))

/-- The majorant of the value: the monomial `∏ s, ρ (slot s)`. -/
def maj (t : Term X Y) (ρ : ι → ℝ) : ℝ :=
  ∏ s, ρ (t.slot s)

variable [DecidableEq ι]

/-- The majorant of the partial derivative in the component `j`: the partial derivative in `ρ j`
of the monomial `∏ s, ρ (slot s)`, each slot of `j` counted once,
`dmaj ρ j = ∑_{slot s = j} ∏_{s' ≠ s} ρ (slot s')`. -/
def dmaj (t : Term X Y) (ρ : ι → ℝ) (j : ι) : ℝ :=
  ∑ s with t.slot s = j, ∏ s' ∈ univ.erase s, ρ (t.slot s')

/-- The majorant is nonnegative at nonnegative radii. -/
theorem dmaj_nonneg (t : Term X Y) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (j : ι) :
    0 ≤ t.dmaj ρ j :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hρ _

/-- The majorant is monotone. -/
theorem dmaj_le_dmaj_add (t : Term X Y) {ρ r : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hr : ∀ i, 0 ≤ r i)
    (j : ι) : t.dmaj ρ j ≤ t.dmaj (ρ + r) j :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => hρ _) fun _ _ =>
    le_add_of_nonneg_right (hr _)

/-- A term of arity at most one has a majorant independent of `ρ`. -/
theorem dmaj_eq_of_d_le_one (t : Term X Y) (h : t.d ≤ 1) (ρ ρ' : ι → ℝ) (j : ι) :
    t.dmaj ρ j = t.dmaj ρ' j := by
  have he : ∀ s : Fin t.d, univ.erase s = ∅ := fun s =>
    eq_empty_of_forall_notMem fun s' hs' =>
      ne_of_mem_erase hs' ((Fin.subsingleton_iff_le_one.2 h).elim _ _)
  simp only [dmaj, he, prod_empty]

/-- `∑ j, dmaj ρ j r j` is the sum over the slots of `r (slot s) ∏_{s' ≠ s} ρ (slot s')`. -/
theorem sum_dmaj_mul [Fintype ι] (t : Term X Y) (ρ r : ι → ℝ) :
    ∑ j, t.dmaj ρ j * r j = ∑ s, r (t.slot s) * ∏ s' ∈ univ.erase s, ρ (t.slot s') := by
  refine (sum_congr rfl fun j _ => ?_).trans (sum_fiberwise univ t.slot _)
  rw [dmaj, sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2, mul_comm]

/-- The remainder majorant `maj (ρ + r) - maj ρ - ∑ j, dmaj ρ j r j` of a term. -/
private theorem maj_add_sub_sub_eq [Fintype ι] (t : Term X Y) (ρ r : ι → ℝ) :
    t.maj (ρ + r) - t.maj ρ - ∑ j, t.dmaj ρ j * r j =
      ∏ s, (ρ (t.slot s) + r (t.slot s)) - ∏ s, ρ (t.slot s) -
        ∑ s, r (t.slot s) * ∏ s' ∈ univ.erase s, ρ (t.slot s') := by
  rw [sum_dmaj_mul]
  rfl

/-- The remainder majorant is nonnegative at nonnegative radii. -/
theorem maj_add_sub_sub_nonneg [Fintype ι] (t : Term X Y) {ρ r : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hr : ∀ i, 0 ≤ r i) : 0 ≤ t.maj (ρ + r) - t.maj ρ - ∑ j, t.dmaj ρ j * r j := by
  rw [maj_add_sub_sub_eq]
  exact prod_add_sub_sub_sum_nonneg (fun s => hρ _) fun s => hr _

/-- A term of arity at most one has the remainder majorant zero. -/
theorem maj_add_sub_sub_eq_zero_of_d_le_one [Fintype ι] (t : Term X Y) (h : t.d ≤ 1)
    (ρ r : ι → ℝ) : t.maj (ρ + r) - t.maj ρ - ∑ j, t.dmaj ρ j * r j = 0 := by
  rw [maj_add_sub_sub_eq, prod_add_sub_sub_sum_eq]
  refine sum_eq_zero fun S hS => absurd ((mem_filter.1 hS).2.trans (card_le_univ S)) ?_
  rw [Fintype.card_fin]
  omega

/-- **The remainder of a term.** For `‖a i‖ ≤ ρ i` and `‖h i‖ ≤ r i`,
`‖t (a + h) - t a - D t (a) h‖ ≤ ‖B‖ (maj (ρ + r) - maj ρ - ∑ j, dmaj ρ j r j)`. -/
theorem norm_eval_add_sub_sub_deriv_le [Fintype ι] (t : Term X Y) {a h : ∀ i, X i}
    {ρ r : ι → ℝ} (ha : ∀ i, ‖a i‖ ≤ ρ i) (hh : ∀ i, ‖h i‖ ≤ r i) :
    ‖t.eval (a + h) - t.eval a - t.deriv a h‖ ≤
      ‖t.B‖ * (t.maj (ρ + r) - t.maj ρ - ∑ j, t.dmaj ρ j * r j) := by
  rw [maj_add_sub_sub_eq, deriv_apply]
  exact norm_map_add_sub_sub_sum_update_le t.B (a := fun s => a (t.slot s))
    (h := fun s => h (t.slot s)) (fun s => ha _) fun s => hh _

/-- The remainder of a term composed with `P` on the output side, with the constant
`ℓ ≥ ‖P ∘ B‖`. -/
theorem norm_comp_eval_add_sub_sub_deriv_le [Fintype ι] (t : Term X Y) (P : Y t.target →L[ℝ] Z)
    {ℓ : ℝ} (hℓ : ‖P.compContinuousMultilinearMap t.B‖ ≤ ℓ) {a h : ∀ i, X i} {ρ r : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hh : ∀ i, ‖h i‖ ≤ r i) :
    ‖P (t.eval (a + h) - t.eval a - t.deriv a h)‖ ≤
      ℓ * (t.maj (ρ + r) - t.maj ρ - ∑ j, t.dmaj ρ j * r j) := by
  have hP : P (t.eval (a + h) - t.eval a - t.deriv a h) =
      P.compContinuousMultilinearMap t.B (fun s => a (t.slot s) + h (t.slot s)) -
        P.compContinuousMultilinearMap t.B (fun s => a (t.slot s)) -
        ∑ s, P.compContinuousMultilinearMap t.B
          (update (fun s => a (t.slot s)) s (h (t.slot s))) := by
    rw [deriv_apply, map_sub, map_sub, map_sum]
    rfl
  rw [hP]
  refine (norm_map_add_sub_sub_sum_update_le _ (a := fun s => a (t.slot s))
    (h := fun s => h (t.slot s)) (fun s => ha _) fun s => hh _).trans ?_
  rw [← maj_add_sub_sub_eq]
  exact mul_le_mul_of_nonneg_right hℓ (t.maj_add_sub_sub_nonneg
    (fun i => (norm_nonneg _).trans (ha i)) fun i => (norm_nonneg _).trans (hh i))

end Term

/-! ## The blocks of the derivative of one term -/

section Blocks

variable [DecidableEq ι] {d : ℕ} {slot : Fin d → ι}

private theorem slotDeriv_single_apply (B : ContinuousMultilinearMap ℝ (fun s => X (slot s)) Z)
    (x : ∀ i, X i) (j : ι) (u : X j) :
    ((B.linearDeriv (Pi.compRightL ℝ X slot x)).comp (Pi.compRightL ℝ X slot)).comp
        (ContinuousLinearMap.single ℝ X j) u =
      ∑ s, B (update (Pi.compRightL ℝ X slot x) s (Pi.single j u (slot s))) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  rfl

private theorem norm_slotDeriv_le (B : ContinuousMultilinearMap ℝ (fun s => X (slot s)) Z)
    {x : ∀ i, X i} {ρ : ι → ℝ} (hx : ∀ i, ‖x i‖ ≤ ρ i) (j : ι) :
    ‖((B.linearDeriv (Pi.compRightL ℝ X slot x)).comp (Pi.compRightL ℝ X slot)).comp
        (ContinuousLinearMap.single ℝ X j)‖ ≤
      ‖B‖ * ∑ s with slot s = j, ∏ s' ∈ univ.erase s, ρ (slot s') := by
  have hρ : ∀ i, 0 ≤ ρ i := fun i => (norm_nonneg _).trans (hx i)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B)
    (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hρ _)) fun u => ?_
  rw [slotDeriv_single_apply, mul_sum, sum_mul, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
    exact (norm_map_update_le B (fun s' => hx (slot s')) s u).trans_eq (by ring)
  · rw [B.map_coord_zero s (by rw [update_self, Pi.single_eq_of_ne h]), norm_zero]

private theorem norm_slotDeriv_sub_le (B : ContinuousMultilinearMap ℝ (fun s => X (slot s)) Z)
    {a x : ∀ i, X i} {ρ r : ι → ℝ} (ha : ∀ i, ‖a i‖ ≤ ρ i) (hx : x ∈ box a r) (j : ι) :
    ‖((B.linearDeriv (Pi.compRightL ℝ X slot x)).comp (Pi.compRightL ℝ X slot) -
        (B.linearDeriv (Pi.compRightL ℝ X slot a)).comp (Pi.compRightL ℝ X slot)).comp
        (ContinuousLinearMap.single ℝ X j)‖ ≤
      ‖B‖ * (∑ s with slot s = j, ∏ s' ∈ univ.erase s, (ρ + r) (slot s') -
        ∑ s with slot s = j, ∏ s' ∈ univ.erase s, ρ (slot s')) := by
  have hx' := mem_box.1 hx
  have hρ : ∀ i, 0 ≤ ρ i := fun i => (norm_nonneg _).trans (ha i)
  have hr : ∀ i, 0 ≤ r i := fun i => (norm_nonneg _).trans (hx' i)
  have hP : ∀ s : Fin d,
      ∏ s' ∈ univ.erase s, ρ (slot s') ≤ ∏ s' ∈ univ.erase s, (ρ + r) (slot s') :=
    fun s => prod_le_prod₀ (fun _ _ => hρ _) fun _ _ => le_add_of_nonneg_right (hr _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B)
    (sub_nonneg.2 (sum_le_sum fun s _ => hP s))) fun u => ?_
  rw [ContinuousLinearMap.sub_comp, _root_.sub_apply, slotDeriv_single_apply,
    slotDeriv_single_apply, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, sum_mul, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
    exact (norm_map_update_sub_le B (fun s' => ha (slot s')) (fun s' => hx' (slot s')) s u).trans_eq
      (by simp only [Pi.add_apply]; ring)
  · rw [B.map_coord_zero s (by rw [update_self, Pi.single_eq_of_ne h]),
      B.map_coord_zero s (by rw [update_self, Pi.single_eq_of_ne h]), sub_zero, norm_zero]

end Blocks

namespace Term

variable [DecidableEq ι]

/-- The block `j` of the derivative of a term: `‖D_j (t.eval) x‖ ≤ ‖B‖ · dmaj ρ j`. -/
theorem norm_deriv_comp_single_le (t : Term X Y) {x : ∀ i, X i} {ρ : ι → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ ρ i) (j : ι) :
    ‖(t.deriv x).comp (ContinuousLinearMap.single ℝ X j)‖ ≤ ‖t.B‖ * t.dmaj ρ j :=
  norm_slotDeriv_le t.B hx j

/-- The block `j` of the derivative of a term composed with `P` on the output side, with the
constant `ℓ ≥ ‖P ∘ B‖`. -/
theorem norm_comp_deriv_comp_single_le (t : Term X Y) (P : Y t.target →L[ℝ] Z) {ℓ : ℝ}
    (hℓ : ‖P.compContinuousMultilinearMap t.B‖ ≤ ℓ) {x : ∀ i, X i} {ρ : ι → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ ρ i) (j : ι) :
    ‖P.comp ((t.deriv x).comp (ContinuousLinearMap.single ℝ X j))‖ ≤ ℓ * t.dmaj ρ j := by
  rw [← ContinuousLinearMap.comp_assoc, comp_deriv]
  exact (norm_slotDeriv_le _ hx j).trans (mul_le_mul_of_nonneg_right hℓ
    (t.dmaj_nonneg (fun i => (norm_nonneg _).trans (hx i)) j))

/-- **The variation of a block at a centre.** For `‖a i‖ ≤ ρ i` and `x` in the box of centre `a`
and radii `r`, the block `j` of the derivative of a term moves by at most
`‖B‖ (dmaj (ρ + r) j - dmaj ρ j)`. -/
theorem norm_deriv_sub_comp_single_le (t : Term X Y) {a x : ∀ i, X i} {ρ r : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hx : x ∈ box a r) (j : ι) :
    ‖(t.deriv x - t.deriv a).comp (ContinuousLinearMap.single ℝ X j)‖ ≤
      ‖t.B‖ * (t.dmaj (ρ + r) j - t.dmaj ρ j) :=
  norm_slotDeriv_sub_le t.B ha hx j

/-- The variation of a block of a term composed with `P` on the output side, with the constant
`ℓ ≥ ‖P ∘ B‖`. -/
theorem norm_comp_deriv_sub_comp_single_le (t : Term X Y) (P : Y t.target →L[ℝ] Z) {ℓ : ℝ}
    (hℓ : ‖P.compContinuousMultilinearMap t.B‖ ≤ ℓ) {a x : ∀ i, X i} {ρ r : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hx : x ∈ box a r) (j : ι) :
    ‖P.comp ((t.deriv x - t.deriv a).comp (ContinuousLinearMap.single ℝ X j))‖ ≤
      ℓ * (t.dmaj (ρ + r) j - t.dmaj ρ j) := by
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_sub, comp_deriv, comp_deriv]
  exact (norm_slotDeriv_sub_le _ ha hx j).trans (mul_le_mul_of_nonneg_right hℓ
    (sub_nonneg.2 (t.dmaj_le_dmaj_add (fun i => (norm_nonneg _).trans (ha i))
      (fun i => (norm_nonneg _).trans (mem_box.1 hx i)) j)))

end Term

/-! ## Polynomial maps -/

section Polynomial

variable [DecidableEq ι] {τ : Type*} [Fintype τ]

/-- The polynomial map `x ↦ c + L x + ∑ k, (ts k).eval x`, each term placed in its output
component. -/
def blockPolyMap (c : ∀ i, Y i) (L : (∀ i, X i) →L[ℝ] ∀ i, Y i) (ts : τ → Term X Y)
    (x : ∀ i, X i) : ∀ i, Y i :=
  c + L x + ∑ k, Pi.single (ts k).target ((ts k).eval x)

/-- The derivative of `blockPolyMap c L ts` at `x`. -/
def blockPolyDeriv (L : (∀ i, X i) →L[ℝ] ∀ i, Y i) (ts : τ → Term X Y) (x : ∀ i, X i) :
    (∀ i, X i) →L[ℝ] ∀ i, Y i :=
  L + ∑ k, (ContinuousLinearMap.single ℝ Y (ts k).target).comp ((ts k).deriv x)

/-- The polynomial map has the derivative `blockPolyDeriv L ts x` at every point. -/
theorem hasFDerivAt_blockPolyMap [Fintype ι] (c : ∀ i, Y i) (L : (∀ i, X i) →L[ℝ] ∀ i, Y i)
    (ts : τ → Term X Y) (x : ∀ i, X i) :
    HasFDerivAt (blockPolyMap c L ts) (blockPolyDeriv L ts x) x := by
  have hsum := HasFDerivAt.fun_sum (u := univ) fun k _ =>
    (ContinuousLinearMap.single ℝ Y (ts k).target).hasFDerivAt.comp x ((ts k).hasFDerivAt x)
  have h := ((hasFDerivAt_const c x).fun_add L.hasFDerivAt).fun_add hsum
  rw [zero_add] at h
  exact h

/-- The block `(i, j)` of the preconditioned variation of the derivative is the sum over the
terms of the block `(i, target)` of `A` composed with the variation of the block `j` of the term. -/
theorem blk_comp_blockPolyDeriv_sub (A : (∀ i, Y i) →L[ℝ] ∀ i, X i)
    (L : (∀ i, X i) →L[ℝ] ∀ i, Y i) (ts : τ → Term X Y) (x a : ∀ i, X i) (i j : ι) :
    blk (A.comp (blockPolyDeriv L ts x - blockPolyDeriv L ts a)) i j =
      ∑ k, (blk A i (ts k).target).comp
        (((ts k).deriv x - (ts k).deriv a).comp (ContinuousLinearMap.single ℝ X j)) := by
  have h : blockPolyDeriv L ts x - blockPolyDeriv L ts a =
      ∑ k, (ContinuousLinearMap.single ℝ Y (ts k).target).comp
        ((ts k).deriv x - (ts k).deriv a) := by
    simp only [blockPolyDeriv, add_sub_add_left_eq_sub, ← sum_sub_distrib,
      ContinuousLinearMap.comp_sub]
  rw [h]
  ext u
  simp only [blk, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum,
    ContinuousLinearMap.proj_apply]

/-- **The block bound of `I - A ∘ D`.** `‖blk (I - A ∘ D) i j‖ ≤ E + V` from a bound `E` of the
block at a reference derivative `D₀` and a bound `V` of the block of the preconditioned
variation `A ∘ (D - D₀)`. -/
theorem norm_blk_id_sub_comp_le [Fintype ι] {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {D₀ D : (∀ i, X i) →L[ℝ] ∀ i, Y i} {i j : ι} {E V : ℝ}
    (hE : ‖blk (I_E - A.comp D₀) i j‖ ≤ E) (hV : ‖blk (A.comp (D - D₀)) i j‖ ≤ V) :
    ‖blk (I_E - A.comp D) i j‖ ≤ E + V := by
  have h : I_E - A.comp D = (I_E - A.comp D₀) - A.comp (D - D₀) := by
    rw [ContinuousLinearMap.comp_sub, sub_sub_sub_cancel_right]
  simp only [blk] at hE hV ⊢
  rw [h, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  exact (norm_sub_le _ _).trans (add_le_add hE hV)

/-- **The variation of the matrix from term labels.** For `‖a i‖ ≤ ρ i`, labels
`ℓ k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms of arity at least two and `x` in the box,
`‖blk (A ∘ (D x - D a)) i j‖ ≤ ∑ k, ℓ k (dmaj_k (ρ + r) j - dmaj_k ρ j)`. Terms of arity at most
one do not contribute. -/
theorem norm_blk_comp_blockPolyDeriv_sub_le {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {L : (∀ i, X i) →L[ℝ] ∀ i, Y i} {ts : τ → Term X Y} {a x : ∀ i, X i} {ρ r : ι → ℝ}
    {i : ι} {ℓ : τ → ℝ} (ha : ∀ i, ‖a i‖ ≤ ρ i)
    (hℓ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk A i (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ k)
    (hx : x ∈ box a r) (j : ι) :
    ‖blk (A.comp (blockPolyDeriv L ts x - blockPolyDeriv L ts a)) i j‖ ≤
      ∑ k, ℓ k * ((ts k).dmaj (ρ + r) j - (ts k).dmaj ρ j) := by
  rw [blk_comp_blockPolyDeriv_sub]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases hd : 2 ≤ (ts k).d
  · exact (ts k).norm_comp_deriv_sub_comp_single_le _ (hℓ k hd) ha hx j
  · have h := (ts k).norm_comp_deriv_sub_comp_single_le (blk A i (ts k).target) le_rfl ha hx j
    rwa [(ts k).dmaj_eq_of_d_le_one (by omega) (ρ + r) ρ, sub_self, mul_zero] at h ⊢

/-- **The matrix of a polynomial map from term labels.** -/
theorem norm_blk_id_sub_comp_blockPolyDeriv_le [Fintype ι] {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {L : (∀ i, X i) →L[ℝ] ∀ i, Y i} {ts : τ → Term X Y} {a x : ∀ i, X i} {ρ r : ι → ℝ}
    {i j : ι} {E : ℝ} {ℓ : τ → ℝ} (ha : ∀ i, ‖a i‖ ≤ ρ i)
    (hE : ‖blk (I_E - A.comp (blockPolyDeriv L ts a)) i j‖ ≤ E)
    (hℓ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk A i (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ k)
    (hx : x ∈ box a r) :
    ‖blk (I_E - A.comp (blockPolyDeriv L ts x)) i j‖ ≤
      E + ∑ k, ℓ k * ((ts k).dmaj (ρ + r) j - (ts k).dmaj ρ j) :=
  norm_blk_id_sub_comp_le hE (norm_blk_comp_blockPolyDeriv_sub_le ha hℓ hx j)

/-- The remainder of a polynomial map is the sum of the remainders of its terms, each placed in
its output component. -/
theorem blockPolyMap_add_sub_sub [Fintype ι] (c : ∀ i, Y i) (L : (∀ i, X i) →L[ℝ] ∀ i, Y i)
    (ts : τ → Term X Y) (a h : ∀ i, X i) :
    blockPolyMap c L ts (a + h) - blockPolyMap c L ts a - blockPolyDeriv L ts a h =
      ∑ k, Pi.single (ts k).target ((ts k).eval (a + h) - (ts k).eval a - (ts k).deriv a h) := by
  simp only [blockPolyMap, blockPolyDeriv, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, map_add, Pi.single_sub, sum_sub_distrib]
  abel

/-- Component `i` of `A` applied to values placed in components is the sum of the blocks. -/
private theorem apply_sum_single_eq_sum_blk [Fintype ι] (A : (∀ i, Y i) →L[ℝ] ∀ i, X i)
    (ts : τ → Term X Y) (v : ∀ k, Y (ts k).target) (i : ι) :
    A (∑ k, Pi.single (ts k).target (v k)) i = ∑ k, blk A i (ts k).target (v k) := by
  rw [map_sum, Finset.sum_apply]
  rfl

/-- **Invariance of the box from the remainders of the terms.** For `‖a i‖ ≤ ρ i`,
`y i ≥ ‖A (f a) i‖`, `E i j ≥ ‖blk (I - A ∘ D a) i j‖` and labels
`ℓ i k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms of arity at least two, the rows
`y i + ∑ j, E i j r j + ∑ k, ℓ i k (maj_k (ρ + r) - maj_k ρ - ∑ j, dmaj_k ρ j r j) ≤ r i`
make the box invariant under `x ↦ x - A (f x)`, `f = blockPolyMap c L ts`. -/
theorem mapsTo_newtonLikeMap_blockPoly [Fintype ι] {c : ∀ i, Y i}
    {L : (∀ i, X i) →L[ℝ] ∀ i, Y i} {ts : τ → Term X Y} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i}
    {a : ∀ i, X i} {ρ r y : ι → ℝ} {E : ι → ι → ℝ} {ℓ : ι → τ → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hy : ∀ i, ‖A (blockPolyMap c L ts a) i‖ ≤ y i)
    (hE : ∀ i j, ‖blk (I_E - A.comp (blockPolyDeriv L ts a)) i j‖ ≤ E i j)
    (hℓ : ∀ i k, 2 ≤ (ts k).d →
      ‖(blk A i (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ i k)
    (hinv : ∀ i, y i + ∑ j, E i j * r j + ∑ k, ℓ i k * ((ts k).maj (ρ + r) - (ts k).maj ρ -
      ∑ j, (ts k).dmaj ρ j * r j) ≤ r i) :
    Set.MapsTo (NewtonLikeMap A (blockPolyMap c L ts)) (box a r) (box a r) := by
  intro x hx
  have hh : ∀ j, ‖(x - a) j‖ ≤ r j := mem_box.1 hx
  set h := x - a with hhdef
  have hxa : x = a + h := by rw [hhdef, add_sub_cancel]
  set D := blockPolyDeriv L ts a
  have hdec : NewtonLikeMap A (blockPolyMap c L ts) x - a = -A (blockPolyMap c L ts a) +
      (I_E - A.comp D : (∀ i, X i) →L[ℝ] ∀ i, X i) h -
        A (blockPolyMap c L ts (a + h) - blockPolyMap c L ts a - D h) := by
    simp only [NewtonLikeMap, hxa, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [blockPolyMap_add_sub_sub] at hdec
  refine mem_box.2 fun i => ?_
  rw [← Pi.sub_apply, hdec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    apply_sum_single_eq_sum_blk]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_neg _).trans_le (hy i)) ((norm_apply_le_sum_blk _ _ _).trans (sum_le_sum fun j _ =>
      mul_le_mul (hE i j) (hh j) (norm_nonneg _) ((norm_nonneg _).trans (hE i j))))))
    ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))).trans (hinv i))
  by_cases hd : 2 ≤ (ts k).d
  · exact (ts k).norm_comp_eval_add_sub_sub_deriv_le _ (hℓ i k hd) ha hh
  · have h0 := (ts k).norm_comp_eval_add_sub_sub_deriv_le (blk A i (ts k).target) le_rfl ha hh
    rwa [(ts k).maj_add_sub_sub_eq_zero_of_d_le_one (by omega), mul_zero] at h0 ⊢

/-! ## The zero of a polynomial map in a box -/

variable [Fintype ι] [∀ i, CompleteSpace (X i)]

/-- **Box zero of a polynomial map, direct form.** With `E i j ≥ ‖blk (I - A ∘ D a) i j‖`, any
`V i j ≥ ‖blk (A ∘ (D x - D a)) i j‖` on the box and `K ≥ E + V`, the conditions
`y + K r ≤ r` and `K r < r` give exactly one zero of the polynomial map in the box. -/
theorem box_zero_of_blockPoly_variation {c : ∀ i, Y i} {L : (∀ i, X i) →L[ℝ] ∀ i, Y i}
    {ts : τ → Term X Y} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i} {a : ∀ i, X i} {r y : ι → ℝ}
    {E V K : ι → ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hA : Function.Injective A)
    (hy : ∀ i, ‖A (blockPolyMap c L ts a) i‖ ≤ y i)
    (hE : ∀ i j, ‖blk (I_E - A.comp (blockPolyDeriv L ts a)) i j‖ ≤ E i j)
    (hV : ∀ x ∈ box a r, ∀ i j,
      ‖blk (A.comp (blockPolyDeriv L ts x - blockPolyDeriv L ts a)) i j‖ ≤ V i j)
    (hK : ∀ i j, E i j + V i j ≤ K i j)
    (hinv : ∀ i, y i + ∑ j, K i j * r j ≤ r i) (hcon : ∀ i, ∑ j, K i j * r j < r i) :
    ∃! x, x ∈ box a r ∧ blockPolyMap c L ts x = 0 :=
  box_zero hr (fun x _ => (hasFDerivAt_blockPolyMap c L ts x).hasFDerivWithinAt) hA hy
    (fun x hx i j => (norm_blk_id_sub_comp_le (hE i j) (hV x hx i j)).trans (hK i j)) hinv hcon

/-- **Box zero of a polynomial map from term labels.** With `‖a i‖ ≤ ρ i`,
`E i j ≥ ‖blk (I - A ∘ D a) i j‖`, labels `ℓ i k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms
of arity at least two and
`K i j ≥ E i j + ∑ k, ℓ i k (dmaj_k (ρ + r) j - dmaj_k ρ j)`, the conditions `y + K r ≤ r`
and `K r < r` give exactly one zero of the polynomial map in the box. -/
theorem box_zero_of_blockPoly {c : ∀ i, Y i} {L : (∀ i, X i) →L[ℝ] ∀ i, Y i}
    {ts : τ → Term X Y} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i} {a : ∀ i, X i} {ρ r y : ι → ℝ}
    {E K : ι → ι → ℝ} {ℓ : ι → τ → ℝ} (hr : ∀ i, 0 ≤ r i) (hA : Function.Injective A)
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hy : ∀ i, ‖A (blockPolyMap c L ts a) i‖ ≤ y i)
    (hE : ∀ i j, ‖blk (I_E - A.comp (blockPolyDeriv L ts a)) i j‖ ≤ E i j)
    (hℓ : ∀ i k, 2 ≤ (ts k).d →
      ‖(blk A i (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ i k)
    (hK : ∀ i j, E i j + ∑ k, ℓ i k * ((ts k).dmaj (ρ + r) j - (ts k).dmaj ρ j) ≤ K i j)
    (hinv : ∀ i, y i + ∑ j, K i j * r j ≤ r i) (hcon : ∀ i, ∑ j, K i j * r j < r i) :
    ∃! x, x ∈ box a r ∧ blockPolyMap c L ts x = 0 :=
  box_zero_of_blockPoly_variation hr hA hy hE
    (fun _ hx i j => norm_blk_comp_blockPolyDeriv_sub_le ha (hℓ i) hx j) hK hinv hcon

/-- **Box zero of a polynomial map, remainder form.** With `‖a i‖ ≤ ρ i`,
`y i ≥ ‖A (f a) i‖`, `E i j ≥ ‖blk (I - A ∘ D a) i j‖` and labels
`ℓ i k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms of arity at least two, the box is invariant
under the invariance rows `y i + ∑ j, E i j r j + ∑ k, ℓ i k (maj_k (ρ + r) - maj_k ρ -
∑ j, dmaj_k ρ j r j) ≤ r i`, which bound the value of each term at the increments, and the
contraction rows `∑ j, K i j η j < η i` at a weight `η` with `0 < η i`, for
`K i j ≥ E i j + ∑ k, ℓ i k (dmaj_k (ρ + r) j - dmaj_k ρ j)`, give exactly one zero of the
polynomial map in the box. -/
theorem box_zero_of_blockPoly_remainder {c : ∀ i, Y i} {L : (∀ i, X i) →L[ℝ] ∀ i, Y i}
    {ts : τ → Term X Y} {A : (∀ i, Y i) →L[ℝ] ∀ i, X i} {a : ∀ i, X i} {ρ r η y : ι → ℝ}
    {E K : ι → ι → ℝ} {ℓ : ι → τ → ℝ} (hr : ∀ i, 0 ≤ r i) (hA : Function.Injective A)
    (ha : ∀ i, ‖a i‖ ≤ ρ i) (hy : ∀ i, ‖A (blockPolyMap c L ts a) i‖ ≤ y i)
    (hE : ∀ i j, ‖blk (I_E - A.comp (blockPolyDeriv L ts a)) i j‖ ≤ E i j)
    (hℓ : ∀ i k, 2 ≤ (ts k).d →
      ‖(blk A i (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ i k)
    (hinv : ∀ i, y i + ∑ j, E i j * r j + ∑ k, ℓ i k * ((ts k).maj (ρ + r) - (ts k).maj ρ -
      ∑ j, (ts k).dmaj ρ j * r j) ≤ r i)
    (hK : ∀ i j, E i j + ∑ k, ℓ i k * ((ts k).dmaj (ρ + r) j - (ts k).dmaj ρ j) ≤ K i j)
    (hη : ∀ i, 0 < η i) (hcon : ∀ i, ∑ j, K i j * η j < η i) :
    ∃! x, x ∈ box a r ∧ blockPolyMap c L ts x = 0 :=
  box_zero_of_mapsTo hr (fun x _ => (hasFDerivAt_blockPolyMap c L ts x).hasFDerivWithinAt) hA
    (fun _ hx i j => (norm_blk_id_sub_comp_blockPolyDeriv_le ha (hE i j) (hℓ i) hx).trans
      (hK i j)) (mapsTo_newtonLikeMap_blockPoly ha hy hE hℓ hinv) hη hcon

end Polynomial

/-! ## Bilinear terms

`Term.bilin i j k β` is the term `x ↦ β (x i) (x j)` of arity two with values in the component
`k`; its majorant variation is `r j` in the component `i` and `r i` in the component `j`
(`Term.dmaj_add_sub_dmaj_bilin`), and its label is any bound of `P ∘ β`
(`Term.norm_comp_bilin_le`).
-/

namespace Term

/-- A continuous bilinear map as a continuous multilinear map on the two arguments
`X (![i, j] 0) = X i` and `X (![i, j] 1) = X j`. -/
private def bilinMultilinear {i j k : ι} (β : X i →L[ℝ] X j →L[ℝ] Y k) :
    ContinuousMultilinearMap ℝ (fun s : Fin 2 => X (![i, j] s)) (Y k) :=
  MultilinearMap.mkContinuous
    { toFun := fun m => β (m 0) (m 1)
      map_update_add' := fun m s x y => by
        obtain rfl | rfl := Fin.exists_fin_two.mp ⟨s, rfl⟩
        · simp only [Function.update_self, Function.update_of_ne one_ne_zero]
          exact (congrArg (fun f => f (m 1)) (map_add β x y)).trans (add_apply _ _ _)
        · simp only [Function.update_self, Function.update_of_ne zero_ne_one]
          exact map_add (β (m 0)) x y
      map_update_smul' := fun m s a x => by
        obtain rfl | rfl := Fin.exists_fin_two.mp ⟨s, rfl⟩
        · simp only [Function.update_self, Function.update_of_ne one_ne_zero]
          exact (congrArg (fun f => f (m 1)) (map_smul β a x)).trans (smul_apply _ _ _)
        · simp only [Function.update_self, Function.update_of_ne zero_ne_one]
          exact map_smul (β (m 0)) a x }
    ‖β‖ fun m => by
      rw [Fin.prod_univ_two, ← mul_assoc]
      exact β.le_opNorm₂ (m 0) (m 1)

private theorem norm_comp_bilinMultilinear_le {i j k : ι} {β : X i →L[ℝ] X j →L[ℝ] Y k}
    (P : Y k →L[ℝ] Z) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ u v, ‖P (β u v)‖ ≤ ℓ * ‖u‖ * ‖v‖) :
    ‖P.compContinuousMultilinearMap (bilinMultilinear β)‖ ≤ ℓ :=
  ContinuousMultilinearMap.opNorm_le_bound hℓ fun m => by
    rw [Fin.prod_univ_two, ← mul_assoc]
    exact h (m 0) (m 1)

/-- The bilinear term with slots in the components `i`, `j` and values in the component `k`:
`x ↦ β (x i) (x j)`. -/
def bilin (i j k : ι) (β : X i →L[ℝ] X j →L[ℝ] Y k) : Term X Y where
  d := 2
  slot := ![i, j]
  target := k
  B := bilinMultilinear β

variable {i j k : ι} {β : X i →L[ℝ] X j →L[ℝ] Y k}

theorem bilin_eval (x : ∀ i, X i) : (bilin i j k β).eval x = β (x i) (x j) := rfl

/-- The label of a bilinear term from a bound of `P ∘ β`. -/
theorem norm_comp_bilin_le (P : Y k →L[ℝ] Z) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ u v, ‖P (β u v)‖ ≤ ℓ * ‖u‖ * ‖v‖) :
    ‖P.compContinuousMultilinearMap (bilin i j k β).B‖ ≤ ℓ :=
  norm_comp_bilinMultilinear_le P hℓ h

/-- The value majorant of a bilinear term: `ρ i ρ j`. -/
theorem maj_bilin (ρ : ι → ℝ) : (bilin i j k β).maj ρ = ρ i * ρ j := by
  show ∏ s : Fin 2, ρ (![i, j] s) = _
  rw [Fin.prod_univ_two]
  rfl

variable [DecidableEq ι]

/-- The majorant of a bilinear term: the slot in `i` contributes `ρ j` to the component `i`,
the slot in `j` contributes `ρ i` to the component `j`. -/
theorem dmaj_bilin (ρ : ι → ℝ) (l : ι) :
    (bilin i j k β).dmaj ρ l = (if i = l then ρ j else 0) + (if j = l then ρ i else 0) := by
  show ∑ s with ![i, j] s = l, ∏ s' ∈ Finset.univ.erase s, ρ (![i, j] s') = _
  rw [Finset.sum_filter, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton,
    Finset.prod_singleton]
  rfl

/-- The variation of the majorant of a bilinear term: `r j` in the component `i` and `r i` in
the component `j`; `2 r i` in the component `i` when `i = j`. -/
theorem dmaj_add_sub_dmaj_bilin (ρ r : ι → ℝ) (l : ι) :
    (bilin i j k β).dmaj (ρ + r) l - (bilin i j k β).dmaj ρ l =
      (if i = l then r j else 0) + (if j = l then r i else 0) := by
  rw [dmaj_bilin, dmaj_bilin, Pi.add_apply, Pi.add_apply]
  split_ifs <;> ring

/-- The remainder majorant of a bilinear term: `r i r j`, the value of the term at the
increments. -/
theorem maj_add_sub_sub_bilin [Fintype ι] (ρ r : ι → ℝ) :
    (bilin i j k β).maj (ρ + r) - (bilin i j k β).maj ρ -
      ∑ l, (bilin i j k β).dmaj ρ l * r l = r i * r j := by
  simp only [maj_bilin, dmaj_bilin, add_mul, ite_mul, zero_mul, sum_add_distrib,
    Fintype.sum_ite_eq, Pi.add_apply]
  ring

end Term

/-! ## Two spaces

On `E₁ × E₂` (any two universes, the family `prodFamily E₁ E₂` of `Core/Box`), `prodTerm i j k β`
is the bilinear term of `β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂` with slots in the components
`i`, `j` and values in the component `k`: its value placed in `F₁ × F₂` is
`prodProj k (β (prodProj i x) (prodProj j x))`, with `prodProj 0 x = (x.1, 0)` and
`prodProj 1 x = (0, x.2)`. A mixed term (`i ≠ j`) has the majorant variations `r j` and `r i`,
a term with both slots in `i` the variation `2 r i`. The eight terms `prodTerms β` give the
quadratic map: `prodPolyMap c L (prodTerms β) = quadMap c L β` (`prodPolyMap_prodTerms`), with
derivative `quadDeriv L β` (`prodPolyDeriv_prodTerms`). `box_zero_of_prodPoly` (term labels)
and `box_zero_of_prodPoly_remainder` (remainder form with a contraction weight) are the box zero
theorems of a polynomial map on `E₁ × E₂`: `box_zero_of_blockPoly` and
`box_zero_of_blockPoly_remainder` over the two families, read through `prodFamilyEquiv`.
-/

universe u₁ u₂ u₃ u₄

section TwoSpaceTerms

open Metric

variable {E₁ : Type u₁} {E₂ : Type u₂} {F₁ : Type u₃} {F₂ : Type u₄}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The projection of `E₁ × E₂` on its component `i`: `prodProj 0 x = (x.1, 0)`,
`prodProj 1 x = (0, x.2)`. -/
def prodProj (i : Fin 2) : E₁ × E₂ →L[ℝ] E₁ × E₂ :=
  (prodFamilyEquiv E₁ E₂).toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (prodFamily E₁ E₂) i ∘L ContinuousLinearMap.proj i ∘L
      (prodFamilyEquiv E₁ E₂).symm.toContinuousLinearMap

@[simp] theorem prodProj_zero_apply (x : E₁ × E₂) : prodProj 0 x = (x.1, 0) := rfl

@[simp] theorem prodProj_one_apply (x : E₁ × E₂) : prodProj 1 x = (0, x.2) := rfl

theorem sum_prodProj (x : E₁ × E₂) : ∑ i, prodProj i x = x := by
  rw [Fin.sum_univ_two, prodProj_zero_apply, prodProj_one_apply, Prod.mk_add_mk, add_zero,
    zero_add]

private theorem norm_prodFamilyEquiv_single (i : Fin 2) (u : prodFamily E₁ E₂ i) :
    ‖prodFamilyEquiv E₁ E₂ (Pi.single i u)‖ = ‖u‖ := by
  rcases (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) i with rfl | rfl
  · change ‖(u.down, (0 : E₂))‖ = ‖u‖
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rfl
  · change ‖((0 : E₁), u.down)‖ = ‖u‖
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    rfl

private theorem norm_prodProj (i : Fin 2) (x : E₁ × E₂) :
    ‖prodProj i x‖ = ‖(prodFamilyEquiv E₁ E₂).symm x i‖ :=
  norm_prodFamilyEquiv_single i _

private theorem prodProj_prodFamilyEquiv_single (i : Fin 2) (u : prodFamily E₁ E₂ i) :
    prodProj i (prodFamilyEquiv E₁ E₂ (Pi.single i u)) = prodFamilyEquiv E₁ E₂ (Pi.single i u) := by
  simp only [prodProj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    ContinuousLinearMap.single_apply]

/-- The bilinear term of `β : E₁ × E₂ →L E₁ × E₂ →L F₁ × F₂` with slots in the components `i`,
`j` and values in the component `k` of the two families. -/
def prodTerm (i j k : Fin 2) (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) :
    Term (prodFamily E₁ E₂) (prodFamily F₁ F₂) :=
  Term.bilin i j k ((ContinuousLinearMap.compL ℝ (prodFamily E₁ E₂ j) (F₁ × F₂)
      (prodFamily F₁ F₂ k) ((ContinuousLinearMap.proj k).comp
        (prodFamilyEquiv F₁ F₂).symm.toContinuousLinearMap)).comp
    (β.bilinearComp
      ((prodFamilyEquiv E₁ E₂).toContinuousLinearMap ∘L ContinuousLinearMap.single ℝ _ i)
      ((prodFamilyEquiv E₁ E₂).toContinuousLinearMap ∘L ContinuousLinearMap.single ℝ _ j)))

/-- The eight bilinear terms of `β`, one for each pair of slots and each output component. -/
def prodTerms (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) :
    Fin 2 × Fin 2 × Fin 2 → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂) :=
  fun p => prodTerm p.1 p.2.1 p.2.2 β

/-- The value of a product term placed in its component: `prodProj k (β (prodProj i x)
(prodProj j x))`. -/
theorem prodFamilyEquiv_single_prodTerm_eval (i j k : Fin 2)
    (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) (x : E₁ × E₂) :
    prodFamilyEquiv F₁ F₂ (Pi.single (prodTerm i j k β).target
      ((prodTerm i j k β).eval ((prodFamilyEquiv E₁ E₂).symm x))) =
      prodProj k (β (prodProj i x) (prodProj j x)) := rfl

/-- The variation of the majorant of a product term, in the component `l`. -/
theorem dmaj_add_sub_dmaj_prodTerm (i j k : Fin 2) (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ρ r : Fin 2 → ℝ) (l : Fin 2) :
    (prodTerm i j k β).dmaj (ρ + r) l - (prodTerm i j k β).dmaj ρ l =
      (if i = l then r j else 0) + (if j = l then r i else 0) :=
  Term.dmaj_add_sub_dmaj_bilin ρ r l

/-- The remainder majorant of a product term: `r i r j`. -/
theorem maj_add_sub_sub_prodTerm (i j k : Fin 2) (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ρ r : Fin 2 → ℝ) :
    (prodTerm i j k β).maj (ρ + r) - (prodTerm i j k β).maj ρ -
      ∑ l, (prodTerm i j k β).dmaj ρ l * r l = r i * r j :=
  Term.maj_add_sub_sub_bilin ρ r

/-- **The label of a product term.** If `‖(A (β (prodProj i x) (prodProj j y))ₖ)ₗ‖ ≤ ℓ ‖x‖ ‖y‖`,
the block `(l, k)` of `A` composed with the term has norm at most `ℓ`. -/
theorem norm_blk_prodFamilyCLM_comp_prodTerm_le (A : F₁ × F₂ →L[ℝ] E₁ × E₂) (l i j k : Fin 2)
    (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ x y : E₁ × E₂,
      ‖prodProj l (A (prodProj k (β (prodProj i x) (prodProj j y))))‖ ≤ ℓ * ‖x‖ * ‖y‖) :
    ‖(blk (prodFamilyCLM A) l (prodTerm i j k β).target).compContinuousMultilinearMap
      (prodTerm i j k β).B‖ ≤ ℓ := by
  refine Term.norm_comp_bilin_le _ hℓ fun u v => ?_
  have hb := h (prodFamilyEquiv E₁ E₂ (Pi.single i u)) (prodFamilyEquiv E₁ E₂ (Pi.single j v))
  rw [prodProj_prodFamilyEquiv_single, prodProj_prodFamilyEquiv_single, norm_prodProj,
    norm_prodFamilyEquiv_single, norm_prodFamilyEquiv_single] at hb
  exact hb

variable {τ : Type*} [Fintype τ]

/-- The polynomial map `x ↦ c + L x + ∑ k, (ts k)(x)` on `E₁ × E₂`, for terms `ts` of the two
families, each value placed in its component. -/
def prodPolyMap (c : F₁ × F₂) (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)) (x : E₁ × E₂) : F₁ × F₂ :=
  prodFamilyEquiv F₁ F₂ (blockPolyMap ((prodFamilyEquiv F₁ F₂).symm c) (prodFamilyCLM L) ts
    ((prodFamilyEquiv E₁ E₂).symm x))

/-- The derivative of `prodPolyMap c L ts` at `x`. -/
def prodPolyDeriv (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)) (x : E₁ × E₂) :
    E₁ × E₂ →L[ℝ] F₁ × F₂ :=
  (prodFamilyEquiv F₁ F₂).toContinuousLinearMap ∘L
    blockPolyDeriv (prodFamilyCLM L) ts ((prodFamilyEquiv E₁ E₂).symm x) ∘L
      (prodFamilyEquiv E₁ E₂).symm.toContinuousLinearMap

theorem prodPolyMap_apply (c : F₁ × F₂) (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)) (x : E₁ × E₂) :
    prodPolyMap c L ts x = c + L x + ∑ k, prodFamilyEquiv F₁ F₂
      (Pi.single (ts k).target ((ts k).eval ((prodFamilyEquiv E₁ E₂).symm x))) := by
  simp only [prodPolyMap, blockPolyMap, map_add, map_sum, ContinuousLinearEquiv.apply_symm_apply,
    prodFamilyCLM_apply]

theorem hasFDerivAt_prodPolyMap (c : F₁ × F₂) (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)) (x : E₁ × E₂) :
    HasFDerivAt (prodPolyMap c L ts) (prodPolyDeriv L ts x) x :=
  (prodFamilyEquiv F₁ F₂).hasFDerivAt.comp x
    ((hasFDerivAt_blockPolyMap _ _ ts _).comp x (prodFamilyEquiv E₁ E₂).symm.hasFDerivAt)

/-- A quadratic map on `E₁ × E₂` is the polynomial map of the eight terms of its bilinear
part. -/
theorem prodPolyMap_prodTerms (c : F₁ × F₂) (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) : prodPolyMap c L (prodTerms β) = quadMap c L β := by
  funext x
  rw [prodPolyMap_apply, quadMap]
  congr 1
  simp only [prodTerms, Fintype.sum_prod_type, prodFamilyEquiv_single_prodTerm_eval, sum_prodProj]
  conv_rhs => rw [← sum_prodProj x]
  simp only [map_sum, _root_.sum_apply]
  exact Finset.sum_comm

theorem prodPolyDeriv_prodTerms (L : E₁ × E₂ →L[ℝ] F₁ × F₂)
    (β : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F₁ × F₂) (x : E₁ × E₂) :
    prodPolyDeriv L (prodTerms β) x = quadDeriv L β x :=
  (hasFDerivAt_prodPolyMap 0 L (prodTerms β) x).unique
    (by rw [prodPolyMap_prodTerms]; exact hasFDerivAt_quadMap 0 L β x)

/-- The conjugate of `I - A ∘ D` at the centre, by the two identifications. -/
private theorem prodFamilyCLM_id_sub_comp_prodPolyDeriv (A : F₁ × F₂ →L[ℝ] E₁ × E₂)
    (L : E₁ × E₂ →L[ℝ] F₁ × F₂) (ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂))
    (a : E₁ × E₂) :
    prodFamilyCLM (I_E - A ∘L prodPolyDeriv L ts a) =
      I_E - prodFamilyCLM A ∘L blockPolyDeriv (prodFamilyCLM L) ts
        ((prodFamilyEquiv E₁ E₂).symm a) :=
  ContinuousLinearMap.ext fun u => by
    simp only [prodFamilyCLM_apply, prodPolyDeriv, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sub,
      ContinuousLinearEquiv.symm_apply_apply]

/-- The four block bounds of `I - A ∘ D a` on `E₁ × E₂` are the block bounds of the conjugate
over the two families. -/
private theorem norm_blk_id_sub_comp_blockPolyDeriv_prod_le {A : F₁ × F₂ →L[ℝ] E₁ × E₂}
    {L : E₁ × E₂ →L[ℝ] F₁ × F₂} {ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)}
    {a : E₁ × E₂} {e₁₁ e₁₂ e₂₁ e₂₂ : ℝ}
    (he₁₁ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₁₁)
    (he₁₂ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₁₂)
    (he₂₁ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₂₁)
    (he₂₂ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₂₂) :
    ∀ i j, ‖blk (I_E - prodFamilyCLM A ∘L blockPolyDeriv (prodFamilyCLM L) ts
      ((prodFamilyEquiv E₁ E₂).symm a)) i j‖ ≤ ![![e₁₁, e₁₂], ![e₂₁, e₂₂]] i j := by
  rw [← prodFamilyCLM_id_sub_comp_prodPolyDeriv A L ts a]
  simp only [Fin.forall_fin_two, norm_blk_prodFamilyCLM_zero_zero,
    norm_blk_prodFamilyCLM_zero_one, norm_blk_prodFamilyCLM_one_zero,
    norm_blk_prodFamilyCLM_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨he₁₁, he₁₂⟩, he₂₁, he₂₂⟩

/-- Exactly one zero of the polynomial map over the two families in the box of radii `![r₁, r₂]`
is exactly one zero of the polynomial map on `E₁ × E₂` in the product of the two closed balls. -/
private theorem existsUnique_prodPolyMap_eq_zero {c : F₁ × F₂} {L : E₁ × E₂ →L[ℝ] F₁ × F₂}
    {ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)} {a : E₁ × E₂} {r₁ r₂ : ℝ}
    (h : ∃! u, u ∈ box ((prodFamilyEquiv E₁ E₂).symm a) ![r₁, r₂] ∧
      blockPolyMap ((prodFamilyEquiv F₁ F₂).symm c) (prodFamilyCLM L) ts u = 0) :
    ∃! x, x ∈ closedBall a.1 r₁ ×ˢ closedBall a.2 r₂ ∧ prodPolyMap c L ts x = 0 :=
  ((prodFamilyEquiv E₁ E₂).symm.toEquiv.existsUnique_congr fun _ =>
    and_congr mem_box_prodFamilyEquiv_symm_iff.symm EmbeddingLike.map_eq_zero_iff).2 h

variable [CompleteSpace E₁] [CompleteSpace E₂]

/-- **Box zero of a polynomial map on `E₁ × E₂` from term labels.** With `‖a₁‖ ≤ ρ₁`,
`‖a₂‖ ≤ ρ₂`, `e i j` bounding the blocks of `I - A ∘ D a`, labels
`ℓᵢ k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms of arity at least two, and
`K i j ≥ e i j + ∑ k, ℓᵢ k (dmaj_k (ρ + r) j - dmaj_k ρ j)`, the two row inequalities give
exactly one zero of the polynomial map in the box. -/
theorem box_zero_of_prodPoly {c : F₁ × F₂} {L : E₁ × E₂ →L[ℝ] F₁ × F₂}
    {ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)} {A : F₁ × F₂ →L[ℝ] E₁ × E₂}
    {a : E₁ × E₂} {ρ₁ ρ₂ r₁ r₂ y₁ y₂ e₁₁ e₁₂ e₂₁ e₂₂ K₁₁ K₁₂ K₂₁ K₂₂ : ℝ} {ℓ₁ ℓ₂ : τ → ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hA : Function.Injective A) (ha₁ : ‖a.1‖ ≤ ρ₁)
    (ha₂ : ‖a.2‖ ≤ ρ₂)
    (hy₁ : ‖(A (prodPolyMap c L ts a)).1‖ ≤ y₁) (hy₂ : ‖(A (prodPolyMap c L ts a)).2‖ ≤ y₂)
    (he₁₁ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₁₁)
    (he₁₂ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₁₂)
    (he₂₁ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₂₁)
    (he₂₂ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₂₂)
    (hℓ₁ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk (prodFamilyCLM A) 0 (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ₁ k)
    (hℓ₂ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk (prodFamilyCLM A) 1 (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ₂ k)
    (hK₁₁ : e₁₁ + ∑ k, ℓ₁ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 0 - (ts k).dmaj ![ρ₁, ρ₂] 0) ≤
      K₁₁)
    (hK₁₂ : e₁₂ + ∑ k, ℓ₁ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 1 - (ts k).dmaj ![ρ₁, ρ₂] 1) ≤
      K₁₂)
    (hK₂₁ : e₂₁ + ∑ k, ℓ₂ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 0 - (ts k).dmaj ![ρ₁, ρ₂] 0) ≤
      K₂₁)
    (hK₂₂ : e₂₂ + ∑ k, ℓ₂ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 1 - (ts k).dmaj ![ρ₁, ρ₂] 1) ≤
      K₂₂)
    (hinv₁ : y₁ + (K₁₁ * r₁ + K₁₂ * r₂) ≤ r₁) (hinv₂ : y₂ + (K₂₁ * r₁ + K₂₂ * r₂) ≤ r₂)
    (hcon₁ : K₁₁ * r₁ + K₁₂ * r₂ < r₁) (hcon₂ : K₂₁ * r₁ + K₂₂ * r₂ < r₂) :
    ∃! x, x ∈ closedBall a.1 r₁ ×ˢ closedBall a.2 r₂ ∧ prodPolyMap c L ts x = 0 :=
  existsUnique_prodPolyMap_eq_zero (box_zero_of_blockPoly (r := ![r₁, r₂]) (y := ![y₁, y₂])
    (K := ![![K₁₁, K₁₂], ![K₂₁, K₂₂]]) (ℓ := ![ℓ₁, ℓ₂])
    (Fin.forall_fin_two.2 ⟨hr₁, hr₂⟩) ((prodFamilyEquiv E₁ E₂).symm.injective.comp
      (hA.comp (prodFamilyEquiv F₁ F₂).injective))
    (Fin.forall_fin_two.2 ⟨ha₁, ha₂⟩) (Fin.forall_fin_two.2 ⟨hy₁, hy₂⟩)
    (norm_blk_id_sub_comp_blockPolyDeriv_prod_le he₁₁ he₁₂ he₂₁ he₂₂)
    (Fin.forall_fin_two.2 ⟨hℓ₁, hℓ₂⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hK₁₁, hK₁₂⟩, Fin.forall_fin_two.2 ⟨hK₂₁, hK₂₂⟩⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_two] using hinv₁,
      by simpa [Fin.sum_univ_two] using hinv₂⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_two] using hcon₁,
      by simpa [Fin.sum_univ_two] using hcon₂⟩))

/-- **Box zero of a polynomial map on `E₁ × E₂`, remainder form.** With `‖a₁‖ ≤ ρ₁`,
`‖a₂‖ ≤ ρ₂`, `e i j` bounding the blocks of `I - A ∘ D a`, labels
`ℓᵢ k ≥ ‖blk A i (target k) ∘ B_k‖` for the terms of arity at least two, the two invariance
rows `yᵢ + (eᵢ₁ r₁ + eᵢ₂ r₂) + ∑ k, ℓᵢ k (maj_k (ρ + r) - maj_k ρ - ∑ j, dmaj_k ρ j r j) ≤ rᵢ`
and the two contraction rows `Kᵢ₁ η₁ + Kᵢ₂ η₂ < ηᵢ` at a weight `η₁, η₂ > 0`, for
`K i j ≥ e i j + ∑ k, ℓᵢ k (dmaj_k (ρ + r) j - dmaj_k ρ j)`, give exactly one zero of the
polynomial map in the box. -/
theorem box_zero_of_prodPoly_remainder {c : F₁ × F₂} {L : E₁ × E₂ →L[ℝ] F₁ × F₂}
    {ts : τ → Term (prodFamily E₁ E₂) (prodFamily F₁ F₂)} {A : F₁ × F₂ →L[ℝ] E₁ × E₂}
    {a : E₁ × E₂} {ρ₁ ρ₂ r₁ r₂ η₁ η₂ y₁ y₂ e₁₁ e₁₂ e₂₁ e₂₂ K₁₁ K₁₂ K₂₁ K₂₂ : ℝ}
    {ℓ₁ ℓ₂ : τ → ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hA : Function.Injective A) (ha₁ : ‖a.1‖ ≤ ρ₁)
    (ha₂ : ‖a.2‖ ≤ ρ₂)
    (hy₁ : ‖(A (prodPolyMap c L ts a)).1‖ ≤ y₁) (hy₂ : ‖(A (prodPolyMap c L ts a)).2‖ ≤ y₂)
    (he₁₁ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₁₁)
    (he₁₂ : ‖ContinuousLinearMap.fst ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₁₂)
    (he₂₁ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ e₂₁)
    (he₂₂ : ‖ContinuousLinearMap.snd ℝ E₁ E₂ ∘L (I_E - A ∘L prodPolyDeriv L ts a) ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ e₂₂)
    (hℓ₁ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk (prodFamilyCLM A) 0 (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ₁ k)
    (hℓ₂ : ∀ k, 2 ≤ (ts k).d →
      ‖(blk (prodFamilyCLM A) 1 (ts k).target).compContinuousMultilinearMap (ts k).B‖ ≤ ℓ₂ k)
    (hinv₁ : y₁ + (e₁₁ * r₁ + e₁₂ * r₂) + ∑ k, ℓ₁ k * ((ts k).maj (![ρ₁, ρ₂] + ![r₁, r₂]) -
      (ts k).maj ![ρ₁, ρ₂] - ∑ j, (ts k).dmaj ![ρ₁, ρ₂] j * ![r₁, r₂] j) ≤ r₁)
    (hinv₂ : y₂ + (e₂₁ * r₁ + e₂₂ * r₂) + ∑ k, ℓ₂ k * ((ts k).maj (![ρ₁, ρ₂] + ![r₁, r₂]) -
      (ts k).maj ![ρ₁, ρ₂] - ∑ j, (ts k).dmaj ![ρ₁, ρ₂] j * ![r₁, r₂] j) ≤ r₂)
    (hK₁₁ : e₁₁ + ∑ k, ℓ₁ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 0 - (ts k).dmaj ![ρ₁, ρ₂] 0) ≤
      K₁₁)
    (hK₁₂ : e₁₂ + ∑ k, ℓ₁ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 1 - (ts k).dmaj ![ρ₁, ρ₂] 1) ≤
      K₁₂)
    (hK₂₁ : e₂₁ + ∑ k, ℓ₂ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 0 - (ts k).dmaj ![ρ₁, ρ₂] 0) ≤
      K₂₁)
    (hK₂₂ : e₂₂ + ∑ k, ℓ₂ k * ((ts k).dmaj (![ρ₁, ρ₂] + ![r₁, r₂]) 1 - (ts k).dmaj ![ρ₁, ρ₂] 1) ≤
      K₂₂)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hcon₁ : K₁₁ * η₁ + K₁₂ * η₂ < η₁) (hcon₂ : K₂₁ * η₁ + K₂₂ * η₂ < η₂) :
    ∃! x, x ∈ closedBall a.1 r₁ ×ˢ closedBall a.2 r₂ ∧ prodPolyMap c L ts x = 0 :=
  existsUnique_prodPolyMap_eq_zero (box_zero_of_blockPoly_remainder (r := ![r₁, r₂])
    (η := ![η₁, η₂]) (y := ![y₁, y₂]) (E := ![![e₁₁, e₁₂], ![e₂₁, e₂₂]])
    (K := ![![K₁₁, K₁₂], ![K₂₁, K₂₂]]) (ℓ := ![ℓ₁, ℓ₂])
    (Fin.forall_fin_two.2 ⟨hr₁, hr₂⟩) ((prodFamilyEquiv E₁ E₂).symm.injective.comp
      (hA.comp (prodFamilyEquiv F₁ F₂).injective))
    (Fin.forall_fin_two.2 ⟨ha₁, ha₂⟩) (Fin.forall_fin_two.2 ⟨hy₁, hy₂⟩)
    (norm_blk_id_sub_comp_blockPolyDeriv_prod_le he₁₁ he₁₂ he₂₁ he₂₂)
    (Fin.forall_fin_two.2 ⟨hℓ₁, hℓ₂⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_two] using hinv₁,
      by simpa [Fin.sum_univ_two] using hinv₂⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hK₁₁, hK₁₂⟩, Fin.forall_fin_two.2 ⟨hK₂₁, hK₂₂⟩⟩)
    (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [Fin.sum_univ_two] using hcon₁,
      by simpa [Fin.sum_univ_two] using hcon₂⟩))

end TwoSpaceTerms

end RadiiPolynomial
