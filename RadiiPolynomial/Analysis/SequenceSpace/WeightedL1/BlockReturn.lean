import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Block returns between two weighted ℓ¹ spaces

Over one index type `S` and two positive weights `w`, `w'`, a *block return*
`blockCLM w w' L M diag htail : ℓ¹_{w'}(S; 𝕜) →L[𝕜] ℓ¹_w(S; 𝕜)` is assembled from

* a layout `L : Layout S d`: an embedding `L.head : Fin d ↪ S` of a finite head with its partial
  inverse `L.index : S → Option (Fin d)`;
* a square head matrix `M : Matrix (Fin d) (Fin d) 𝕜` acting on the head coordinates;
* a diagonal tail symbol `diag : S → 𝕜` acting off the head, with a tail bound
  `htail : ∃ D, ∀ p, L.index p = none → ‖diag p‖ w p ≤ D w' p`.

In coordinates, `(A x)_(L.head i) = ∑ j, M i j x_(L.head j)` (`toRealSeq_blockCLM_head`) and
`(A x)_p = diag p x_p` off the head (`toRealSeq_blockCLM_tail`).

## Formation and the sharp norm

The map is formed with no numerical gate on the head: its construction constant is the
automatic budget `max D (∑ j, (∑ i, ‖M i j‖ w (L.head i)) / w' (L.head j))`, which needs
only positivity of the weights and finiteness of the head. The sharp bound is a separate
theorem, `norm_blockCLM_le`: head-column budgets `∑ i, ‖M i j‖ w (L.head i) ≤ C w' (L.head j)`
and the tail budget `‖diag p‖ w p ≤ C w' p` give `‖A‖ ≤ C` (through
`lpOneAlg.norm_le_of_cols`).

## The defect by covered columns

For `T : ℓ¹_w →L[𝕜] ℓ¹_{w'}`, a column `T e_q` is *covered* when it splits as a part that
`A` returns exactly plus a remainder `E`:

* head column: `T e_(L.head j) = embed w' L n + E` gives
  `(I − A T) e_(L.head j) = embed w L (e_j − M n) − A E` (`defect_single_head`; no condition
  on the head coordinates of `E`);
* tail column: `T e_q = λ e_q + E` with `diag q · λ = 1` gives `(I − A T) e_q = −A E`
  (`defect_single_tail`).

Both are one covered-column identity. `norm_defect_le` assembles the column bounds into
`‖I − A T‖ ≤ Z`, and `blockCLM_injective_of_defect` derives injectivity of `A` from a right
defect `‖I − A D‖ < 1`; invertibility of the head and nonvanishing of the tail symbol are
derived, not assumed.

## When to use it, and the neighbouring routes

Use this construction when an approximate inverse maps between two different weighted ℓ¹
spaces on the same index type (a weak and a strong weight), with a finite head placed by an
arbitrary layout and a diagonal tail. It is consumed by the cycle and chart returns of
`Examples/Parameterization/LorenzCycleConnection`.

* The one-weight route `lpOneAlg.finMatrixCLM H A − tailProj H` (used by
  `Examples/Fourier/Exponential`) acts on a single space `lpOneAlg M E`, with its head given as
  a `Finset` and its tail fixed to `−I`; it carries no layout and no second weight.
* `Operators/BlockDiagonal` keeps the finite-plus-tail operators on products `(ℓ¹_ν)^L` of the
  natural-index Taylor carrier, their composition and the raw-IVP defect; it does not cover an
  arbitrary index type, two weights or a layout.
-/

open scoped BigOperators

noncomputable section

namespace RadiiPolynomial

namespace lpOneAlg

namespace BlockReturn

/-! ### Layouts -/

/-- A finite head of size `d` in the index type `S`: the embedding `head` with its partial
inverse `index` (`index p = some j` exactly when `p = head j`). -/
structure Layout (S : Type*) (d : ℕ) where
  /-- The head indices. -/
  head : Fin d ↪ S
  /-- The partial inverse of `head`; `none` off the head. -/
  index : S → Option (Fin d)
  /-- `index` inverts `head`. -/
  index_head : ∀ j, index (head j) = some j
  /-- `index` returns only head positions. -/
  head_index : ∀ {p j}, index p = some j → head j = p

namespace Layout

variable {S : Type*} {d : ℕ} (L : Layout S d)

/-- The head as a finite set of indices. -/
private def headSet : Finset S := Finset.univ.map L.head

private theorem index_eq_none_of_not_mem {p : S} (h : p ∉ L.headSet) : L.index p = none := by
  cases he : L.index p with
  | none => rfl
  | some j =>
    exact absurd (L.head_index he ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩) h

private theorem head_ne_of_index_none {p : S} (hp : L.index p = none) (i : Fin d) :
    L.head i ≠ p := by
  rintro rfl
  rw [L.index_head] at hp
  contradiction

end Layout

/-! ### Head vectors -/

section Embed

variable {𝕜 : Type*} [NormedField 𝕜] {S : Type*} {d : ℕ} [DecidableEq S]
variable (w : S → ℝ) [PosWeight w] (L : Layout S d)

/-- A finite vector placed in the head: `embed w L v = ∑ i, v i e_(L.head i)`. -/
def embed (v : Fin d → 𝕜) : lpOneAlg S (WeightedScalar 𝕜 w) :=
  ∑ i, single (L.head i) (v i)

/-- Head coordinates of a head vector. -/
theorem toRealSeq_embed_head (v : Fin d → 𝕜) (i : Fin d) :
    toRealSeq (embed w L v) (L.head i) = v i := by
  simp [embed, toRealSeq_finset_sum, toRealSeq_single, L.head.injective.eq_iff]

/-- A head vector vanishes off the head. -/
theorem toRealSeq_embed_tail (v : Fin d → 𝕜) {p : S} (hp : L.index p = none) :
    toRealSeq (embed w L v) p = 0 := by
  have hne (i : Fin d) : p ≠ L.head i := fun h => L.head_ne_of_index_none hp i h.symm
  simp [embed, toRealSeq_finset_sum, toRealSeq_single, hne]

omit [DecidableEq S] in
/-- The norm of a vector with finite support `s`, as a finite weighted sum. -/
private theorem norm_eq_sum_of_support (x : lpOneAlg S (WeightedScalar 𝕜 w)) (s : Finset S)
    (hs : ∀ p ∉ s, toRealSeq x p = 0) :
    ‖x‖ = ∑ p ∈ s, ‖toRealSeq x p‖ * w p := by
  rw [norm_eq_tsum x, tsum_eq_sum (fun p hp => by
    rw [norm_eq_abs_toReal_mul_weight, hs p hp, norm_zero, zero_mul])]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight]

/-- The norm of a head vector: `‖embed w L v‖ = ∑ i, ‖v i‖ w (L.head i)`. -/
theorem norm_embed (v : Fin d → 𝕜) : ‖embed w L v‖ = ∑ i, ‖v i‖ * w (L.head i) := by
  rw [norm_eq_sum_of_support w (embed w L v) L.headSet, Layout.headSet, Finset.sum_map]
  · simp only [toRealSeq_embed_head]
  · exact fun p hp => toRealSeq_embed_tail w L v (L.index_eq_none_of_not_mem hp)

end Embed

/-! ### Formation -/

section Columns

variable {𝕜 : Type*} [NormedField 𝕜] {S : Type*} {d : ℕ} [DecidableEq S]
variable (w w' : S → ℝ) [PosWeight w] [PosWeight w']
variable (L : Layout S d) (M : Matrix (Fin d) (Fin d) 𝕜) (diag : S → 𝕜)

/-- The columns of the block return: the head-matrix column at a head index, the tail atom off
the head. -/
private def column (p : S) : lpOneAlg S (WeightedScalar 𝕜 w) :=
  match L.index p with
  | some j => embed w L (fun i => M i j)
  | none => single p (diag p)

omit [PosWeight w'] in
private theorem column_bound (C : ℝ)
    (hhead : ∀ j, ∑ i, ‖M i j‖ * w (L.head i) ≤ C * w' (L.head j))
    (htail : ∀ p, L.index p = none → ‖diag p‖ * w p ≤ C * w' p) (p : S) :
    ‖column w L M diag p‖ ≤ C * w' p := by
  unfold column
  split
  next j he =>
    rw [norm_embed, ← L.head_index he]
    exact hhead j
  next he =>
    simpa only [norm_single, WeightedScalar.fiberTrivialization_weight] using htail p he

/-- The automatic formation budget: the tail bound `D`, or the sum of the weighted head-column
ratios if larger. -/
private def formationBudget (D : ℝ) : ℝ :=
  max D (∑ j, (∑ i, ‖M i j‖ * w (L.head i)) / w' (L.head j))

omit [DecidableEq S] in
private theorem formation_head (D : ℝ) (j : Fin d) :
    ∑ i, ‖M i j‖ * w (L.head i) ≤ formationBudget w w' L M D * w' (L.head j) := by
  have hcol (k : Fin d) : 0 ≤ (∑ i, ‖M i k‖ * w (L.head i)) / w' (L.head k) :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg _))
      (PosWeight.weight_nonneg _)
  exact (div_le_iff₀ (PosWeight.weight_pos _)).mp
    ((Finset.single_le_sum (fun k _ => hcol k) (Finset.mem_univ j)).trans (le_max_right D _))

omit [DecidableEq S] [PosWeight w] in
private theorem formation_tail {D : ℝ}
    (hD : ∀ p, L.index p = none → ‖diag p‖ * w p ≤ D * w' p) (p : S)
    (hp : L.index p = none) :
    ‖diag p‖ * w p ≤ formationBudget w w' L M D * w' p :=
  (hD p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (PosWeight.weight_nonneg _))

end Columns

section Map

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {S : Type*} {d : ℕ}
variable [DecidableEq S] (w w' : S → ℝ) [PosWeight w] [PosWeight w']
variable (L : Layout S d) (M : Matrix (Fin d) (Fin d) 𝕜) (diag : S → 𝕜)
variable (htail : ∃ D, ∀ p, L.index p = none → ‖diag p‖ * w p ≤ D * w' p)

/-- **The block return** `A : ℓ¹_{w'}(S; 𝕜) →L[𝕜] ℓ¹_w(S; 𝕜)`: the head matrix `M` on the
head placed by `L`, the diagonal symbol `diag` off the head. Formed from the tail bound `htail`
alone, by `lpOneAlg.liftCLM` at the automatic budget; the sharp operator bound is
`norm_blockCLM_le`. -/
def blockCLM : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w) :=
  liftCLM (column w L M diag) (formationBudget w w' L M htail.choose) (fun p => by
    simpa only [WeightedScalar.fiberTrivialization_weight] using
      column_bound w w' L M diag _ (formation_head w w' L M _)
        (formation_tail w w' L M diag htail.choose_spec) p)

private theorem blockCLM_single (p : S) (z : 𝕜) :
    blockCLM w w' L M diag htail (single p z) = z • column w L M diag p := by
  rw [blockCLM, liftCLM_single]

/-- A head atom is sent to the head vector of its matrix column. -/
theorem blockCLM_single_head (j : Fin d) (z : 𝕜) :
    blockCLM w w' L M diag htail (single (L.head j) z) = z • embed w L (fun i => M i j) := by
  rw [blockCLM_single]
  simp only [column, L.index_head]

/-- A tail atom is multiplied by the tail symbol. -/
theorem blockCLM_single_tail {p : S} (hp : L.index p = none) (z : 𝕜) :
    blockCLM w w' L M diag htail (single p z) = single p (z * diag p) := by
  rw [blockCLM_single]
  simp only [column, hp]
  rw [single_smul (E := WeightedScalar 𝕜 w) p (diag p), smul_smul,
    ← single_smul (E := WeightedScalar 𝕜 w) p (z * diag p)]

/-- Head rows: `(A x)_(L.head i) = ∑ j, M i j x_(L.head j)`. -/
theorem toRealSeq_blockCLM_head (x : lpOneAlg S (WeightedScalar 𝕜 w')) (i : Fin d) :
    toRealSeq (blockCLM w w' L M diag htail x) (L.head i) =
      ∑ j, M i j * toRealSeq x (L.head j) := by
  let lhs : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] 𝕜 :=
    (coeffCLM (E := WeightedScalar 𝕜 w) (L.head i)).comp (blockCLM w w' L M diag htail)
  let rhs : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] 𝕜 :=
    ∑ j, M i j • coeffCLM (E := WeightedScalar 𝕜 w') (L.head j)
  have h : lhs = rhs := by
    apply continuousLinearMap_ext
    intro p
    simp only [lhs, rhs, ContinuousLinearMap.comp_apply, blockCLM_single, one_smul,
      _root_.sum_apply, _root_.smul_apply, coeffCLM_apply,
      toRealSeq_single, smul_eq_mul]
    cases hp : L.index p with
    | none =>
      have hn (j : Fin d) : L.head j ≠ p := L.head_ne_of_index_none hp j
      simp [column, hp, toRealSeq_single, hn]
    | some j =>
      rw [← L.head_index hp]
      simp [column, L.index_head, toRealSeq_embed_head, L.head.injective.eq_iff]
  simpa [lhs, rhs, smul_eq_mul] using DFunLike.congr_fun h x

/-- Tail rows: `(A x)_p = diag p x_p` off the head. -/
theorem toRealSeq_blockCLM_tail (x : lpOneAlg S (WeightedScalar 𝕜 w')) {p : S}
    (hp : L.index p = none) :
    toRealSeq (blockCLM w w' L M diag htail x) p = diag p * toRealSeq x p := by
  let lhs : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] 𝕜 :=
    (coeffCLM (E := WeightedScalar 𝕜 w) p).comp (blockCLM w w' L M diag htail)
  let rhs : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] 𝕜 :=
    diag p • coeffCLM (E := WeightedScalar 𝕜 w') p
  have h : lhs = rhs := by
    apply continuousLinearMap_ext
    intro q
    simp only [lhs, rhs, ContinuousLinearMap.comp_apply, blockCLM_single, one_smul,
      _root_.smul_apply, coeffCLM_apply, toRealSeq_single, smul_eq_mul]
    cases hq : L.index q with
    | none => by_cases he : p = q <;> simp [column, hq, toRealSeq_single, he]
    | some j =>
      have he : p ≠ q := by rintro rfl; rw [hp] at hq; contradiction
      simp [column, hq, toRealSeq_embed_tail w L _ hp, he]
  simpa [lhs, rhs, smul_eq_mul] using DFunLike.congr_fun h x

/-- The block return of a head vector is the head vector of `M n`. -/
private theorem blockCLM_embed (n : Fin d → 𝕜) :
    blockCLM w w' L M diag htail (embed w' L n) = embed w L (fun i => ∑ k, M i k * n k) := by
  apply ext_toRealSeq
  funext p
  cases hp : L.index p with
  | none =>
    rw [toRealSeq_blockCLM_tail w w' L M diag htail _ hp, toRealSeq_embed_tail w' L _ hp,
      toRealSeq_embed_tail w L _ hp, mul_zero]
  | some i =>
    rw [← L.head_index hp, toRealSeq_blockCLM_head, toRealSeq_embed_head]
    simp only [toRealSeq_embed_head]

/-! ### The defect by covered columns -/

/-- The covered-column identity: if `T e_q = u + E`, then
`(I − A T) e_q = (e_q − A u) − A E`. Both public column faces are instances. -/
private theorem defect_single_of_cover
    (T : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w')) (q : S)
    (u E : lpOneAlg S (WeightedScalar 𝕜 w')) (hcover : T (single q 1) = u + E) :
    (ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp T) (single q 1) =
      (single q 1 - blockCLM w w' L M diag htail u) - blockCLM w w' L M diag htail E := by
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, hcover, map_add]
  abel

/-- **Head column.** If `T e_(L.head j) = embed w' L n + E` (any remainder `E`), then
`(I − A T) e_(L.head j) = embed w L (e_j − M n) − A E`. -/
theorem defect_single_head
    (T : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w')) (j : Fin d)
    (n : Fin d → 𝕜) (E : lpOneAlg S (WeightedScalar 𝕜 w'))
    (hcover : T (single (L.head j) 1) = embed w' L n + E) :
    (ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp T) (single (L.head j) 1) =
      embed w L (fun i => (if i = j then 1 else 0) - ∑ k, M i k * n k) -
        blockCLM w w' L M diag htail E := by
  rw [defect_single_of_cover w w' L M diag htail T _ _ E hcover, blockCLM_embed]
  congr 1
  apply ext_toRealSeq
  funext p
  rw [toRealSeq_sub, Pi.sub_apply, toRealSeq_single]
  cases hp : L.index p with
  | none =>
    have hne : p ≠ L.head j := (L.head_ne_of_index_none hp j).symm
    simp only [hne, toRealSeq_embed_tail w L _ hp, ite_false, sub_zero]
  | some i =>
    rw [← L.head_index hp, toRealSeq_embed_head, toRealSeq_embed_head]
    simp only [L.head.injective.eq_iff]

/-- **Tail column (cancellation).** Off the head, if `T e_q = λ e_q + E` and the tail symbol
inverts `λ` (`diag q · λ = 1`), then `(I − A T) e_q = −A E`. -/
theorem defect_single_tail
    (T : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w')) {q : S}
    (hq : L.index q = none) (lam : 𝕜) (E : lpOneAlg S (WeightedScalar 𝕜 w'))
    (hcover : T (single q 1) = lam • single q 1 + E) (hinv : diag q * lam = 1) :
    (ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp T) (single q 1) =
      -blockCLM w w' L M diag htail E := by
  rw [defect_single_of_cover w w' L M diag htail T q _ E hcover, map_smul,
    blockCLM_single_tail w w' L M diag htail hq, one_mul,
    single_smul (E := WeightedScalar 𝕜 w) q (diag q), smul_smul, mul_comm, hinv, one_smul,
    sub_self, zero_sub]

/-! ### Detection: the algebraic half -/

private theorem head_surjective_of_surjective
    (hsurj : Function.Surjective (blockCLM w w' L M diag htail)) :
    Function.Surjective M.mulVecLin := by
  intro v
  obtain ⟨x, hx⟩ := hsurj (embed w L v)
  refine ⟨fun j => toRealSeq x (L.head j), funext fun i => ?_⟩
  rw [Matrix.mulVecLin_apply]
  change (∑ j, M i j * toRealSeq x (L.head j)) = v i
  rw [← toRealSeq_blockCLM_head w w' L M diag htail, hx, toRealSeq_embed_head]

private theorem diag_ne_zero_of_surjective
    (hsurj : Function.Surjective (blockCLM w w' L M diag htail)) {p : S}
    (hp : L.index p = none) : diag p ≠ 0 := by
  intro hz
  obtain ⟨x, hx⟩ := hsurj (single p 1)
  have ht := toRealSeq_blockCLM_tail w w' L M diag htail x hp
  rw [hx, toRealSeq_single, ite_eq_left rfl, hz, zero_mul] at ht
  exact one_ne_zero ht

private theorem injective_of_surjective
    (hsurj : Function.Surjective (blockCLM w w' L M diag htail)) :
    Function.Injective (blockCLM w w' L M diag htail) := by
  have hM := LinearMap.injective_iff_surjective.mpr
    (head_surjective_of_surjective w w' L M diag htail hsurj)
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have hz : (fun j => toRealSeq x (L.head j)) = 0 := hM (by
    rw [map_zero]
    funext i
    rw [Matrix.mulVecLin_apply]
    change (∑ j, M i j * toRealSeq x (L.head j)) = 0
    rw [← toRealSeq_blockCLM_head w w' L M diag htail, hx, toRealSeq_zero, Pi.zero_apply])
  apply ext_toRealSeq
  funext p
  rw [toRealSeq_zero, Pi.zero_apply]
  cases hp : L.index p with
  | some j => simpa only [L.head_index hp, Pi.zero_apply] using congrFun hz j
  | none =>
    have h := toRealSeq_blockCLM_tail w w' L M diag htail x hp
    rw [hx, toRealSeq_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (diag_ne_zero_of_surjective w w' L M diag htail hsurj hp)

end Map

section Norm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {S : Type*} {d : ℕ}
variable [DecidableEq S] (w w' : S → ℝ) [PosWeight w] [PosWeight w']
variable (L : Layout S d) (M : Matrix (Fin d) (Fin d) 𝕜) (diag : S → 𝕜)
variable (htail : ∃ D, ∀ p, L.index p = none → ‖diag p‖ * w p ≤ D * w' p)

omit [CompleteSpace 𝕜] [PosWeight w] in
/-- Operator bound from weighted column bounds (bridge to `lpOneAlg.norm_le_of_cols`). -/
private theorem opNorm_le_of_cols {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (W : lpOneAlg S (WeightedScalar 𝕜 w') →L[𝕜] F) (b : ℝ) (hb : 0 ≤ b)
    (hcol : ∀ p, ‖W (single p 1)‖ ≤ b * w' p) : ‖W‖ ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ hb (norm_le_of_cols W (by
    simpa only [WeightedScalar.fiberTrivialization_weight] using hcol))

/-- **Sharp norm.** Head-column budgets `∑ i, ‖M i j‖ w (L.head i) ≤ C w' (L.head j)` and the tail
budget `‖diag p‖ w p ≤ C w' p` bound the block return by `C`. -/
theorem norm_blockCLM_le (C : ℝ) (hC : 0 ≤ C)
    (hhead : ∀ j, ∑ i, ‖M i j‖ * w (L.head i) ≤ C * w' (L.head j))
    (htailC : ∀ p, L.index p = none → ‖diag p‖ * w p ≤ C * w' p) :
    ‖blockCLM w w' L M diag htail‖ ≤ C :=
  opNorm_le_of_cols w' _ C hC fun p => by
    rw [blockCLM_single, one_smul]
    exact column_bound w w' L M diag C hhead htailC p

/-- **The defect by covered columns.** Every head column is covered as
`T e_(L.head j) = embed w' L (n j) + Ehead j` and every tail column as
`T e_q = lam q • e_q + Etail q` with `diag q · lam q = 1`; the head defects
`e_j − M (n j)` together with the returned remainders bound `‖I − A T‖ ≤ Z`. -/
theorem norm_defect_le
    (T : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w')) (Z : ℝ)
    (hZ : 0 ≤ Z) (n : Fin d → Fin d → 𝕜) (Ehead : Fin d → lpOneAlg S (WeightedScalar 𝕜 w'))
    (hcoverHead : ∀ j, T (single (L.head j) 1) = embed w' L (n j) + Ehead j)
    (hhead : ∀ j, ∑ i, ‖(if i = j then 1 else 0) - ∑ k, M i k * n j k‖ * w (L.head i) +
      ‖blockCLM w w' L M diag htail (Ehead j)‖ ≤ Z * w (L.head j))
    (lam : S → 𝕜) (Etail : S → lpOneAlg S (WeightedScalar 𝕜 w'))
    (hcoverTail : ∀ q, L.index q = none → T (single q 1) = lam q • single q 1 + Etail q)
    (hinv : ∀ q, L.index q = none → diag q * lam q = 1)
    (htailZ : ∀ q, L.index q = none → ‖blockCLM w w' L M diag htail (Etail q)‖ ≤ Z * w q) :
    ‖ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp T‖ ≤ Z := by
  refine opNorm_le_of_cols w _ Z hZ fun q => ?_
  cases hq : L.index q with
  | none =>
    rw [defect_single_tail w w' L M diag htail T hq (lam q) (Etail q) (hcoverTail q hq)
      (hinv q hq), norm_neg]
    exact htailZ q hq
  | some j =>
    rw [← L.head_index hq, defect_single_head w w' L M diag htail T j (n j) (Ehead j)
      (hcoverHead j)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_embed]
    exact hhead j

/-! ### Detection -/

private theorem surjective_of_defect
    (D : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w'))
    (hδ : ‖ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp D‖ < 1) :
    Function.Surjective (blockCLM w w' L M diag htail) := by
  let W : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w) :=
    (blockCLM w w' L M diag htail).comp D
  change ‖(1 : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w)) - W‖ < 1
    at hδ
  obtain ⟨u, hu⟩ : IsUnit W := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hδ
  intro y
  refine ⟨D ((↑(u⁻¹) : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] _) y), ?_⟩
  change W _ = y
  rw [← hu]
  exact congrArg (fun F : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] _ => F y) (Units.mul_inv u)

/-- **Detection.** A right defect `‖I − A D‖ < 1` makes the block return injective. The head is
square and the tail diagonal; invertibility of `M` and nonvanishing of `diag` off the head are
derived (Neumann series for surjectivity, then finite dimension on the head). -/
theorem blockCLM_injective_of_defect
    (D : lpOneAlg S (WeightedScalar 𝕜 w) →L[𝕜] lpOneAlg S (WeightedScalar 𝕜 w'))
    (hδ : ‖ContinuousLinearMap.id 𝕜 (lpOneAlg S (WeightedScalar 𝕜 w)) -
        (blockCLM w w' L M diag htail).comp D‖ < 1) :
    Function.Injective (blockCLM w w' L M diag htail) :=
  injective_of_surjective w w' L M diag htail (surjective_of_defect w w' L M diag htail D hδ)

end Norm

end BlockReturn

end lpOneAlg

end RadiiPolynomial

end
