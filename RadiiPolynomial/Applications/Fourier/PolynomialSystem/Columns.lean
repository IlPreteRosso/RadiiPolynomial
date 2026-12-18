import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.ProductColumns
import RadiiPolynomial.Applications.Fourier.PolynomialSystem

/-!
# The column rules of a polynomial system with a finite head

Let `X = WeightedLp M E p` be framed over `𝕜` and let `V = Fin L → X` carry the maximum norm; the
statements with a convolution kernel take an additive commutative group `M` of modes, the defect
statements the commutative monoid that `G` needs, the others any index type. The scalar atom of
the component `j` at the mode `k` is `e_{j,k} = Pi.single j (single k 1)`. With one finite head
`F`, a matrix symbol `μ` and its tail inverse `d n = Pi.tailSymbol ↑F μ n` (zero on `F`), write
`P = P_F`, `Q = Q_F`, `T = Pi.tailDiag ↑F μ hd`.

## The head operator of a finite table

A table `m : Fin L → M → Fin L → M → 𝕜` gives the bounded operator
`(M_h v)_i = ∑_{n ∈ F} e_n ∑_j ∑_{k ∈ F} m i n j k · v_{j,k}` (`Pi.headMatrix`,
`Pi.coeff_headMatrix`, in `WeightedLp/Operators/ProductHead`): it reads and writes the head only,
and its column `(j, k)` is the table column for `k ∈ F` and zero for `k ∉ F`
(`Pi.coeff_headMatrix_single`).

## Operators with a kernel

An operator `J : V →L[𝕜] V` has the kernel `c l j : M → 𝕜` when
`coeff (J e_{j,k})_l n = c l j (n - k)` for all `j k l n`; the kernel is supported in a finite set
`D` when `c l j δ = 0` for `δ ∉ D`. The exact Jacobian of a polynomial system at a centre of finite
support is such an operator.

## The exact column rules

For every column `(j, k)` and output `(i, n)`, with `M_h = Pi.headMatrix F m`:

* `T J + M_h P J Q`:
  `∑ l, d n i l c l j (n - k) + 1_{k ∉ F, n ∈ F} ∑ l ∑_{k' ∈ F} m i n l k' c l j (k' - k)`
  (`coeff_tailDiag_comp_add_headLeakage_single`);
* `A_X = M_h P + T`: `1_{n, k ∈ F} m i n j k + 1_{n = k} d k i j` (`coeff_AX_headMatrix_single`);
* `P − M_h K_F` with `K_F = Λ_F − P J P`: on `F × F`,
  `1_{n = k, i = j} − ∑ l (m i n l k μ k l j − ∑_{k' ∈ F} m i n l k' c l j (k' - k))`, zero
  elsewhere
  (`coeff_headDefect_single`);
* the defect `G x̄` through the residual `R = rawF μ f g x̄`:
  `1_{n ∈ F} ∑ i ∑_{k ∈ F} m l n i k R i k + ∑ j d n l j R j n` (`coeff_G_headMatrix`, from
  `coeff_G`).

## The bounds on ℓ¹

On `X = WeightedLp M E 1` with weight `ω`, each bound is stated in the form consumed by the column
bound on a product of ℓ¹ spaces (`Pi.opNorm_le_of_columns`: columns of mass at most `b i j ω k`,
row sums `∑ j, b i j ≤ C`, `0 ≤ C`). The mass of a column is the finite sum, over the outputs `n`
where the rule can be nonzero, of the norm of the rule times `ω n`. Every signed inner sum (over
`l` and over the head index of the table) sits inside one norm; across outputs no cancellation
exists.

* `‖T J + M_h P J Q‖ ≤ Z₁` (`norm_tailDiag_comp_add_headLeakage_le`): with a finite window
  `W ⊇ F`, the exact mass for the columns that meet `W` through `D`, and for every other column
  the mass `∑ δ ∈ D, ‖∑ l, d (k + δ) i l c l j δ‖ ω (k + δ)` (the head term vanishes there). The
  second hypothesis is the one place where the symbol's own mathematics enters; no premise on the
  form of `μ` is made.
* `‖A_X‖ ≤ Λ` (`norm_AX_headMatrix_le`): the table column masses on the head and
  `‖d k i j‖ ≤ b i j` off the head (the weights cancel there).
* `‖P − M_h K_F‖ ≤ Z₀` (`norm_headDefect_le`): the column masses on `F × F`.
* `‖G x̄‖ ≤ Y₀` (`norm_G_headMatrix_le`): a finite sum over the head through the table and a finite
  sum over the support of the residual off the head.
-/

open scoped ENNReal NNReal
open Metric

noncomputable section

namespace RadiiPolynomial.WeightedLp.Pi

section HeadMatrix

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- The head operator of a table reads the head only: `M_h P_F = M_h`. -/
private theorem headMatrix_headProj_apply (F : Finset M) (m : ι → M → ι → M → 𝕜)
    (v : ι → WeightedLp M E p) : headMatrix F m (headProj (𝕜 := 𝕜) F v) = headMatrix F m v :=
  funext fun i => ext_coeff <| funext fun n => by
    rw [coeff_headMatrix, coeff_headMatrix]
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k hk => ?_) rfl
    rw [headProj_apply, coeff_headProj, ite_eq_left hk]

omit [Fintype ι] in
/-- The head projection of a scalar atom: `P_F e_{j,k} = 1_{k ∈ F} e_{j,k}`. -/
private theorem headProj_single [DecidableEq ι] (F : Finset M) (j : ι) (k : M) :
    headProj (𝕜 := 𝕜) F
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜)) : ι → WeightedLp M E p) =
      if k ∈ F then Pi.single j (single k 1) else 0 := by
  split_ifs with hk
  all_goals refine funext fun l => ext_coeff <| funext fun n => ?_
  all_goals rw [headProj_apply, coeff_headProj]
  · split_ifs with hn
    · rfl
    · rw [coeff_single_single, ite_eq_right fun h : l = j ∧ n = k => hn (h.2 ▸ hk)]
  · rw [Pi.zero_apply, coeff_zero, Pi.zero_apply, coeff_single_single]
    split_ifs with hn h <;> first | rfl | exact absurd (h.2 ▸ hn) hk

omit [Fintype ι] in
/-- The tail projection of a scalar atom: `Q_F e_{j,k} = 1_{k ∉ F} e_{j,k}`. -/
private theorem tailProj_single [DecidableEq ι] (F : Finset M) (j : ι) (k : M) :
    tailProj (𝕜 := 𝕜) F
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜)) : ι → WeightedLp M E p) =
      if k ∈ F then 0 else Pi.single j (single k 1) := by
  split_ifs with hk
  all_goals refine funext fun l => ext_coeff <| funext fun n => ?_
  all_goals rw [tailProj_apply, coeff_tailProj]
  · rw [Pi.zero_apply, coeff_zero, Pi.zero_apply, coeff_single_single]
    split_ifs with hn h <;> first | rfl | exact absurd (h.2 ▸ hk) hn
  · split_ifs with hn
    · rw [coeff_single_single, ite_eq_right fun h : l = j ∧ n = k => hk (h.2 ▸ hn)]
    · rfl

end HeadMatrix

end RadiiPolynomial.WeightedLp.Pi

namespace RadiiPolynomial.Fourier.PolynomialSystem

open RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge

/-! ### The exact column rules -/

section PreconditionerColumns

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The columns of `A_X = M_h P + T` for a table head**: the column `(j, k)` has the output
`1_{n, k ∈ F} m i n j k + 1_{n = k} d k i j` at `(i, n)`, with the tail inverse
`d = tailSymbol ↑F μ` (the table on head columns, `d k i j` at `n = k` off the head). -/
theorem coeff_AX_headMatrix_single (j : Fin L) (k : M) (i : Fin L) (n : M) :
    coeff (AX F μ hd (Pi.headMatrix F m)
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜)) : Fin L → WeightedLp M E p) i) n =
      (if n ∈ F ∧ k ∈ F then m i n j k else 0) +
        if n = k then Pi.tailSymbol (F : Set M) μ k i j else 0 := by
  rw [AX, add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
    coeff_add, Pi.add_apply, Pi.headMatrix_headProj_apply, Pi.coeff_headMatrix_single,
    Pi.coeff_tailDiag]
  congr 1
  rcases eq_or_ne n k with rfl | hnk
  · simp only [Pi.coeff_single_single, and_true, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Pi.coeff_single_single, hnk, and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]

end PreconditionerColumns

section KernelColumns

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddCommGroup M] [DecidableEq M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The columns of `T J + M_h P J Q`** for an operator `J` with the kernel `c`
(`coeff (J e_{j,k})_l n = c l j (n - k)`): the column `(j, k)` has the output
`∑ l, d n i l c l j (n - k) + 1_{k ∉ F, n ∈ F} ∑ l, ∑ k' ∈ F, m i n l k' c l j (k' - k)` at
`(i, n)`, with the tail inverse `d = tailSymbol ↑F μ`. -/
theorem coeff_tailDiag_comp_add_headLeakage_single
    (J : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
    (c : Fin L → Fin L → M → 𝕜)
    (hJ : ∀ j k l n, coeff (J (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) l) n =
      c l j (n - k))
    (j : Fin L) (k : M) (i : Fin L) (n : M) :
    coeff ((Pi.tailDiag (F : Set M) μ hd ∘L J +
        Pi.headMatrix F m ∘L Pi.headProj F ∘L J ∘L Pi.tailProj F)
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) i) n =
      ∑ l, Pi.tailSymbol (F : Set M) μ n i l * c l j (n - k) +
        if k ∉ F ∧ n ∈ F then ∑ l, ∑ k' ∈ F, m i n l k' * c l j (k' - k) else 0 := by
  rw [add_apply, Pi.add_apply, coeff_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Pi.coeff_tailDiag]
  simp only [hJ, ContinuousLinearMap.comp_apply, Pi.tailProj_single]
  congr 1
  by_cases hk : k ∈ F
  · rw [ite_eq_left hk, map_zero, map_zero, map_zero, Pi.zero_apply, coeff_zero, Pi.zero_apply,
      ite_eq_right fun h : k ∉ F ∧ n ∈ F => h.1 hk]
  · rw [ite_eq_right hk, Pi.headMatrix_headProj_apply, Pi.coeff_headMatrix]
    simp only [hJ, hk, not_false_eq_true, true_and]

/-- **The columns of the head defect `P − M_h K_F`**, `K_F = Λ_F − P J P`, for an operator `J`
with the kernel `c`: the column `(j, k)` has, at `(i, n)` with `n, k ∈ F`, the output
`1_{n = k, i = j} − ∑ l, (m i n l k μ k l j − ∑ k' ∈ F, m i n l k' c l j (k' - k))`, and zero
outside `F × F`. -/
theorem coeff_headDefect_single
    (J : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
    (c : Fin L → Fin L → M → 𝕜)
    (hJ : ∀ j k l n, coeff (J (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) l) n =
      c l j (n - k))
    (j : Fin L) (k : M) (i : Fin L) (n : M) :
    coeff ((Pi.headProj F - Pi.headMatrix F m ∘L Pi.headBlock F μ J :
          (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) i) n =
      if n ∈ F ∧ k ∈ F then
        (if n = k ∧ i = j then 1 else 0) -
          ∑ l, (m i n l k * μ k l j - ∑ k' ∈ F, m i n l k' * c l j (k' - k))
      else 0 := by
  have hK : ∀ l, ∀ k' ∈ F,
      coeff (Pi.headBlock F μ J (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) l) k' =
        (if k' = k then μ k l j else 0) - if k ∈ F then c l j (k' - k) else 0 := by
    intro l k' hk'
    rw [Pi.headBlock, sub_apply, Pi.sub_apply, coeff_sub, Pi.sub_apply,
      Pi.coeff_headDiag, ite_eq_left hk', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Pi.headProj_apply, coeff_headProj, ite_eq_left hk',
      Pi.headProj_single]
    congr 1
    · rcases eq_or_ne k' k with rfl | hk
      · simp only [Pi.coeff_single_single, and_true, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [Pi.coeff_single_single, hk, and_false, ↓reduceIte, mul_zero,
          Finset.sum_const_zero]
    · split_ifs
      · exact hJ j k l k'
      · rw [map_zero, Pi.zero_apply, coeff_zero, Pi.zero_apply]
  rw [sub_apply, Pi.sub_apply, coeff_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, Pi.coeff_headMatrix, Pi.headProj_apply, coeff_headProj]
  by_cases hn : n ∈ F
  · rw [ite_eq_left hn, ite_eq_left hn, Pi.coeff_single_single]
    by_cases hk : k ∈ F
    · rw [ite_eq_left (show n ∈ F ∧ k ∈ F from ⟨hn, hk⟩)]
      congr 1
      · exact if_congr and_comm rfl rfl
      · refine Finset.sum_congr rfl fun l _ => ?_
        trans ∑ k' ∈ F, m i n l k' * ((if k' = k then μ k l j else 0) - c l j (k' - k))
        · exact Finset.sum_congr rfl fun k' hk' => by rw [hK l k' hk', ite_eq_left hk]
        · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', hk,
            ↓reduceIte]
    · rw [ite_eq_right fun h : n ∈ F ∧ k ∈ F => hk h.2,
        ite_eq_right fun h : i = j ∧ n = k => hk (h.2 ▸ hn), zero_sub,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k' hk' => by
        rw [hK l k' hk', ite_eq_right hk, ite_eq_right fun h : k' = k => hk (h ▸ hk'), sub_zero,
          mul_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right fun h : _ ∧ _ => hn h.1, sub_zero]

end KernelColumns

section DefectColumns

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The defect of a system with a table head** through the residual `R = rawF μ f g a`: where
`det μ(k)` is a unit off `F`,
`coeff (G a l) n = 1_{n ∈ F} ∑ i, ∑ k ∈ F, m l n i k R i k + ∑ j, d n l j R j n` (`coeff_G`, with
the table evaluated on the head realization of the residual). -/
theorem coeff_G_headMatrix (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) (a : Fin L → WeightedLp M E p) (l : Fin L) (n : M) :
    coeff (G h F μ hd (Pi.headMatrix F m) f g a l) n =
      (if n ∈ F then ∑ i, ∑ k ∈ F, m l n i k * rawF μ f g a i k else 0) +
        ∑ j, Pi.tailSymbol (F : Set M) μ n l j * rawF μ f g a j n := by
  rw [coeff_G h F μ hd (Pi.headMatrix F m) f g hμ a l n, Pi.coeff_headMatrix]
  congr 1
  refine if_congr Iff.rfl (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k hk => ?_) rfl
  rw [coeff_sum_single, ite_eq_left hk]

end DefectColumns

/-! ### The bounds on ℓ¹ in the form of the column bound -/

section PreconditionerBound

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The norm of `A_X` for a table head on ℓ¹**: if every head column of the table has mass
`∑ n ∈ F, ‖m i n j k‖ ω n ≤ b i j ω k`, the tail inverse satisfies `‖d k i j‖ ≤ b i j` off the
head, and `∑ j, b i j ≤ Λ` for every row with `0 ≤ Λ`, then `‖A_X‖ ≤ Λ`. -/
theorem norm_AX_headMatrix_le {b : Fin L → Fin L → ℝ} {Λ : ℝ}
    (hhead : ∀ i j, ∀ k ∈ F, ∑ n ∈ F, ‖m i n j k‖ * FiberTrivialization.weight (E := E) n ≤
      b i j * FiberTrivialization.weight (E := E) k)
    (htail : ∀ i j, ∀ k ∉ F, ‖Pi.tailSymbol (F : Set M) μ k i j‖ ≤ b i j)
    (hC : ∀ i, ∑ j, b i j ≤ Λ) (hΛ : 0 ≤ Λ) :
    ‖AX (E := E) (p := 1) F μ hd (Pi.headMatrix F m)‖ ≤ Λ := by
  refine Pi.opNorm_le_of_columns _ (fun i j k => ?_) hC hΛ
  refine (norm_eq_sum_of_coeff_eq _ (F ∪ {k}) _
    (fun n => coeff_AX_headMatrix_single F μ hd m j k i n) fun n hn => ?_).trans_le ?_
  · rw [Finset.mem_union, Finset.mem_singleton, not_or] at hn
    rw [ite_eq_right fun h : _ ∧ _ => hn.1 h.1, ite_eq_right hn.2, add_zero]
  · by_cases hk : k ∈ F
    · rw [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hk)]
      refine (Finset.sum_congr rfl fun n hn => ?_).trans_le (hhead i j k hk)
      rw [ite_eq_left ⟨hn, hk⟩, Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk), Matrix.zero_apply,
        ite_self, add_zero]
    · rw [Finset.sum_union (Finset.disjoint_singleton_right.2 hk), Finset.sum_singleton,
        Finset.sum_eq_zero fun n hn => by
          rw [ite_eq_right fun h : _ ∧ _ => hk h.2, ite_eq_right fun h : n = k => hk (h ▸ hn),
            add_zero, norm_zero, zero_mul],
        zero_add, ite_eq_right fun h : _ ∧ _ => hk h.2, ite_eq_left rfl, zero_add]
      exact mul_le_mul_of_nonneg_right (htail i j k hk) (FiberTrivialization.weight_nonneg k)

end PreconditionerBound

section KernelBounds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [AddCommGroup M] [DecidableEq M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The norm of `T J + M_h P J Q` on ℓ¹** for an operator `J` with the kernel `c` supported in
the finite set `D`, with a finite window `W ⊇ F`: if every column `k` that meets `W` through `D`
has the exact mass (the rule's norm times `ω n`, summed over the outputs `n ∈ F ∪ (k + D)`) at
most `b i j ω k`, every other column has
`∑ δ ∈ D, ‖∑ l, d (k + δ) i l c l j δ‖ ω (k + δ) ≤ b i j ω k`, and `∑ j, b i j ≤ Z₁` for every
row with `0 ≤ Z₁`, then `‖T J + M_h P J Q‖ ≤ Z₁`. -/
theorem norm_tailDiag_comp_add_headLeakage_le
    (J : (Fin L → WeightedLp M E 1) →L[𝕜] (Fin L → WeightedLp M E 1))
    (c : Fin L → Fin L → M → 𝕜) (D : Finset M)
    (hJ : ∀ j k l n, coeff (J (Pi.single j (single (E := E) (p := 1) k (1 : 𝕜))) l) n =
      c l j (n - k))
    (hc : ∀ l j, ∀ δ ∉ D, c l j δ = 0)
    (W : Finset M) (hFW : F ⊆ W) {b : Fin L → Fin L → ℝ} {Z₁ : ℝ}
    (hnear : ∀ i j k, (∃ δ ∈ D, k + δ ∈ W) →
      ∑ n ∈ F ∪ D.image (fun δ => k + δ),
        ‖∑ l, Pi.tailSymbol (F : Set M) μ n i l * c l j (n - k) +
          if k ∉ F ∧ n ∈ F then ∑ l, ∑ k' ∈ F, m i n l k' * c l j (k' - k) else 0‖ *
          FiberTrivialization.weight (E := E) n ≤
        b i j * FiberTrivialization.weight (E := E) k)
    (hfar : ∀ i j k, (∀ δ ∈ D, k + δ ∉ W) →
      ∑ δ ∈ D, ‖∑ l, Pi.tailSymbol (F : Set M) μ (k + δ) i l * c l j δ‖ *
          FiberTrivialization.weight (E := E) (k + δ) ≤
        b i j * FiberTrivialization.weight (E := E) k)
    (hC : ∀ i, ∑ j, b i j ≤ Z₁) (hZ₁ : 0 ≤ Z₁) :
    ‖Pi.tailDiag (F : Set M) μ hd ∘L J +
        Pi.headMatrix F m ∘L Pi.headProj F ∘L J ∘L Pi.tailProj F‖ ≤ Z₁ := by
  refine Pi.opNorm_le_of_columns _ (fun i j k => ?_) hC hZ₁
  refine (norm_eq_sum_of_coeff_eq _ (F ∪ D.image fun δ => k + δ) _
    (fun n => coeff_tailDiag_comp_add_headLeakage_single F μ hd m J c hJ j k i n)
    fun n hn => ?_).trans_le ?_
  · -- Off `F ∪ (k + D)` the kernel vanishes and the head term is off.
    rw [Finset.mem_union, not_or, Finset.mem_image, not_exists] at hn
    have hδ : n - k ∉ D := fun h => hn.2 (n - k) ⟨h, add_sub_cancel k n⟩
    rw [ite_eq_right fun h : _ ∧ _ => hn.1 h.2, add_zero]
    exact Finset.sum_eq_zero fun l _ => by rw [hc l j _ hδ, mul_zero]
  · by_cases hnear' : ∃ δ ∈ D, k + δ ∈ W
    · exact hnear i j k hnear'
    · -- A far column: no shift lands in `W ⊇ F`, so only the outputs `k + D` remain.
      push Not at hnear'
      have hcF : ∀ l, ∀ k' ∈ F, c l j (k' - k) = 0 := fun l k' hk' =>
        hc l j _ fun hδ => hnear' _ hδ (by rw [add_sub_cancel]; exact hFW hk')
      refine ((Finset.sum_subset Finset.subset_union_right fun n hn hn' => ?_).symm.trans
        ?_).trans_le (hfar i j k hnear')
      · have hnF : n ∈ F := (Finset.mem_union.1 hn).resolve_right hn'
        rw [Pi.tailSymbol_of_mem (Finset.mem_coe.2 hnF)]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k' hk' => by
          rw [hcF l k' hk', mul_zero], ite_self, norm_zero, zero_mul]
      · rw [Finset.sum_image fun x _ y _ h => add_left_cancel h]
        refine Finset.sum_congr rfl fun δ hδ => ?_
        rw [add_sub_cancel_left, ite_eq_right fun h : _ ∧ _ => hnear' δ hδ (hFW h.2), add_zero]

/-- **The norm of the head defect `P − M_h K_F` on ℓ¹**, `K_F = Λ_F − P J P`, for an operator `J`
with the kernel `c`: if every head column has the mass, over the head outputs, of the rule
`1_{n = k, i = j} − ∑ l, (m i n l k μ k l j − ∑ k' ∈ F, m i n l k' c l j (k' - k))` at most
`b i j ω k`, and `∑ j, b i j ≤ Z₀` for every row with `0 ≤ Z₀`, then `‖P − M_h K_F‖ ≤ Z₀`. -/
theorem norm_headDefect_le
    (J : (Fin L → WeightedLp M E 1) →L[𝕜] (Fin L → WeightedLp M E 1))
    (c : Fin L → Fin L → M → 𝕜)
    (hJ : ∀ j k l n, coeff (J (Pi.single j (single (E := E) (p := 1) k (1 : 𝕜))) l) n =
      c l j (n - k))
    {b : Fin L → Fin L → ℝ} {Z₀ : ℝ}
    (hcol : ∀ i j, ∀ k ∈ F,
      ∑ n ∈ F, ‖(if n = k ∧ i = j then 1 else 0) -
          ∑ l, (m i n l k * μ k l j - ∑ k' ∈ F, m i n l k' * c l j (k' - k))‖ *
          FiberTrivialization.weight (E := E) n ≤
        b i j * FiberTrivialization.weight (E := E) k)
    (hC : ∀ i, ∑ j, b i j ≤ Z₀) (hZ₀ : 0 ≤ Z₀) :
    ‖Pi.headProj F - Pi.headMatrix F m ∘L Pi.headBlock F μ J‖ ≤ Z₀ := by
  -- Every column has its mass on the head outputs.
  have hmass : ∀ i j k, ‖(Pi.headProj F - Pi.headMatrix F m ∘L Pi.headBlock F μ J :
      (Fin L → WeightedLp M E 1) →L[𝕜] (Fin L → WeightedLp M E 1))
        (Pi.single j (single k 1)) i‖ =
      ∑ n ∈ F, ‖if n ∈ F ∧ k ∈ F then (if n = k ∧ i = j then 1 else 0) -
          ∑ l, (m i n l k * μ k l j - ∑ k' ∈ F, m i n l k' * c l j (k' - k))
        else 0‖ * FiberTrivialization.weight (E := E) n := fun i j k =>
    norm_eq_sum_of_coeff_eq _ F _ (fun n => coeff_headDefect_single F μ m J c hJ j k i n)
      fun n hn => ite_eq_right fun h : _ ∧ _ => hn h.1
  rcases F.eq_empty_or_nonempty with hF | ⟨k₀, hk₀⟩
  · -- Without a head every column vanishes.
    refine Pi.opNorm_le_of_columns (b := 0) _ (fun i j k => ?_)
      (fun i => by simpa only [Pi.zero_apply, Finset.sum_const_zero] using hZ₀) hZ₀
    rw [hmass, hF, Finset.sum_empty, Pi.zero_apply, Pi.zero_apply, zero_mul]
  · -- A head column forces `0 ≤ b i j`; the columns off the head vanish.
    have hb : ∀ i j, 0 ≤ b i j := fun i j =>
      (mul_nonneg_iff_of_pos_right (FiberTrivialization.weight_pos (E := E) k₀)).1
        ((Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _)
          (FiberTrivialization.weight_nonneg n)).trans (hcol i j k₀ hk₀))
    refine Pi.opNorm_le_of_columns _ (fun i j k => ?_) hC hZ₀
    rw [hmass]
    by_cases hk : k ∈ F
    · exact (Finset.sum_congr rfl fun n hn => by rw [ite_eq_left ⟨hn, hk⟩]).trans_le (hcol i j k hk)
    · rw [Finset.sum_eq_zero fun n _ => by
        rw [ite_eq_right fun h : _ ∧ _ => hk h.2, norm_zero, zero_mul]]
      exact mul_nonneg (hb i j) (FiberTrivialization.weight_nonneg k)

end KernelBounds

section DefectBound

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [Fact ((1 : ℝ≥0∞) ≠ ∞)]
  {q : ℝ≥0∞} [(1 : ℝ≥0∞).HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E 1)] [IsScalarTower ℝ 𝕜 (WeightedLp M E 1)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (m : Fin L → M → Fin L → M → 𝕜)

/-- **The defect bound of a system with a table head on ℓ¹**: where `det μ(k)` is a unit off `F`
and the residual `R = rawF μ f g x̄` vanishes off `F ∪ S`, if every row `l` has
`∑ n ∈ F, ‖∑ i, ∑ k ∈ F, m l n i k R i k‖ ω n + ∑ n ∈ S \ F, ‖∑ j, d n l j R j n‖ ω n ≤ Y₀`
with `0 ≤ Y₀`, then `‖G x̄‖ ≤ Y₀`. -/
theorem norm_G_headMatrix_le (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E 1)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar : Fin L → WeightedLp M E 1} (S : Finset M)
    (hS : ∀ i, ∀ n ∉ F ∪ S, rawF μ f g xBar i n = 0) {Y₀ : ℝ}
    (hY : ∀ l,
      ∑ n ∈ F, ‖∑ i, ∑ k ∈ F, m l n i k * rawF μ f g xBar i k‖ *
          FiberTrivialization.weight (E := E) n +
        ∑ n ∈ S \ F, ‖∑ j, Pi.tailSymbol (F : Set M) μ n l j * rawF μ f g xBar j n‖ *
          FiberTrivialization.weight (E := E) n ≤ Y₀)
    (hY₀ : 0 ≤ Y₀) :
    ‖G h F μ hd (Pi.headMatrix F m) f g xBar‖ ≤ Y₀ := by
  refine (pi_norm_le_iff_of_nonneg hY₀).2 fun l => ?_
  refine (norm_eq_sum_of_coeff_eq _ (F ∪ S) _
    (fun n => coeff_G_headMatrix h F μ hd m f g hμ xBar l n) fun n hn => ?_).trans_le ?_
  · rw [ite_eq_right fun h => hn (Finset.mem_union_left S h), zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [hS j n hn, mul_zero]
  · rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    refine le_of_eq_of_le ?_ (hY l)
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left hn, Pi.tailSymbol_of_mem (Finset.mem_coe.2 hn)]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_right (Finset.mem_sdiff.1 hn).2, zero_add]

end DefectBound

end RadiiPolynomial.Fourier.PolynomialSystem
