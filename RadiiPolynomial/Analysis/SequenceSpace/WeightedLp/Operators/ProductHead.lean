import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.FiniteBlock

/-!
# One finite head and a matrix tail on a finite product of weighted ℓᵖ spaces

Let `X = WeightedLp M E p` be framed over `𝕜` and let `ι` be a finite type of components; the
product `ι → X` carries the maximum norm.

## Block operators

A matrix of operators `T : ι → ι → (V →L[𝕜] V)` on any normed space `V` acts on `ι → V` by
`(T v) i = ∑ j, T i j (v j)` (`Pi.blockOp`, `Pi.blockOp_apply`). In the maximum norm, an operator
acting by a matrix of blocks has norm at most `B` once `0 ≤ B` and every row sum of the block
norms is at most `B` (`Pi.opNorm_le_of_apply_eq_sum`).

## Matrix symbols

A matrix symbol `d : M → Matrix ι ι 𝕜` with bounded entries acts mode by mode,
`coeff ((D_d a) i) n = ∑ j, d n i j * coeff (a j) n` (`Pi.diagCLM`, `Pi.coeff_diagCLM`). In the
maximum norm, `‖D_d‖ ≤ B` as soon as `‖d n i j‖ ≤ C i j` for every mode with `0 ≤ C i j`, and
`∑ j, C i j ≤ B` for every row with `0 ≤ B` (`Pi.norm_diagCLM_le`); on one element `a`,
`‖D_d a‖ ≤ B` as soon as `∑ j, C i j ‖a j‖ ≤ B` for every row (`Pi.norm_diagCLM_apply_le`).

## One head for every component

One finite head `F` serves all components: the head and tail projections act componentwise
(`Pi.headProj`, `Pi.tailProj`, `Q_F = I − P_F`), the head diagonal of a symbol
`μ : M → Matrix ι ι 𝕜` is the matrix symbol `1_F μ` (`Pi.headDiag`, `P_F Λ_F = Λ_F = Λ_F P_F`),
and the
range of `P_F` is finite-dimensional (`Pi.finiteDimensional_range_headProj`). The head block
`K_F = Λ_F − P_F L P_F` of an operator `L` has its range in the head, and the approximate
derivative `B_F = A K_F + Q_F` of a head operator `A` has the defect `I − B_F = P_F − A K_F`
(`Pi.id_sub_blockMap`).

## The tail inverse

The tail inverse of `μ` off a set `S` of modes is `d n = 0` for `n ∈ S` and the matrix inverse
`d n = (μ n)⁻¹` for `n ∉ S` (`Pi.tailSymbol`). For `n` outside `S` with `det μ(n)` a unit, `d n * μ n = 1`
(`Pi.tailSymbol_mul_of_notMem`) and `d n` is a unit; the matrix inverse of a singular matrix is
`0`. Its matrix diagonal is the tail inverse `T_S` (`Pi.tailDiag`).

## Raw zeros

Let `G u` and a raw family `R u` satisfy the coefficient identity
`coeff (G u i) k = coeff (M_h (J (R u)) i) k + ∑ j, d k i j * R u j k`, where `J` realizes the head
of a raw family, the projected head solver `P_F M_h` is injective on the head range, and `d`
vanishes on `F` and is a unit off `F`. Then `G u = 0 ↔ R u = 0`
(`Pi.eq_zero_iff_of_coeff_eq_headSolve`).
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.WeightedLp.Pi

section Blocks

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} [Fintype ι] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The block operator** of a matrix of operators `T : ι → ι → (V →L[𝕜] V)` on the finite
product `ι → V`: `(T v) i = ∑ j, T i j (v j)`. -/
def blockOp (T : ι → ι → V →L[𝕜] V) : (ι → V) →L[𝕜] (ι → V) :=
  ContinuousLinearMap.pi fun i => ∑ j, (T i j).comp (ContinuousLinearMap.proj j)

/-- The components of a block operator: `(T v) i = ∑ j, T i j (v j)`. -/
@[simp] theorem blockOp_apply (T : ι → ι → V →L[𝕜] V) (v : ι → V) (i : ι) :
    blockOp T v i = ∑ j, T i j (v j) := by
  simp only [blockOp, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

end Blocks

section HeadMatrix

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- **The head operator of a finite table** `m : ι → M → ι → M → 𝕜` on the head `F`:
`(M_h v)_i = ∑_{n ∈ F} e_n ∑_j ∑_{k ∈ F} m i n j k · coeff (v j) k`, the block operator of the
finite matrices `(n, k) ↦ m i n j k` on `F`. -/
def headMatrix (F : Finset M) (m : ι → M → ι → M → 𝕜) :
    (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  blockOp fun i j => finMatrixCLM (E := E) (p := p) F fun n k => m i n j k

/-- The head operator of a table in coordinates:
`coeff ((M_h v) i) n = 1_{n ∈ F} ∑ j, ∑ k ∈ F, m i n j k * coeff (v j) k`. -/
theorem coeff_headMatrix (F : Finset M) (m : ι → M → ι → M → 𝕜) (v : ι → WeightedLp M E p)
    (i : ι) (n : M) :
    coeff (headMatrix F m v i) n =
      if n ∈ F then ∑ j, ∑ k ∈ F, m i n j k * coeff (v j) k else 0 := by
  rw [headMatrix, blockOp_apply, coeff_sum]
  by_cases hn : n ∈ F <;> simp only [coeff_finMatrixCLM, hn, ↓reduceIte, Finset.sum_const_zero]

omit [Fact (1 ≤ p)] [Fintype ι] in
/-- The coordinates of the scalar atom `e_{j,k}` of the product:
`coeff (e_{j,k} l) n = [l = j ∧ n = k]`. -/
theorem coeff_single_single [DecidableEq ι] (j : ι) (k : M) (l : ι) (n : M) :
    coeff ((Pi.single j (single (E := E) (p := p) k (1 : 𝕜)) : ι → WeightedLp M E p) l) n =
      if l = j ∧ n = k then 1 else 0 := by
  rcases eq_or_ne l j with rfl | hl
  · rw [Pi.single_eq_same, coeff_single, Pi.single_apply]
    simp only [true_and]
  · rw [Pi.single_eq_of_ne hl, coeff_zero, Pi.zero_apply, ite_eq_right fun h : _ ∧ _ => hl h.1]

/-- **The columns of the head operator of a table**: the column `(j, k)` is the table column
`n ↦ m i n j k` on the head for `k ∈ F`, and zero for `k ∉ F`. -/
theorem coeff_headMatrix_single [DecidableEq ι] (F : Finset M) (m : ι → M → ι → M → 𝕜)
    (j : ι) (k : M) (i : ι) (n : M) :
    coeff (headMatrix F m
        (Pi.single j (single (E := E) (p := p) k (1 : 𝕜)) : ι → WeightedLp M E p) i) n =
      if n ∈ F ∧ k ∈ F then m i n j k else 0 := by
  rw [coeff_headMatrix, Finset.sum_eq_single j (fun l _ hl => Finset.sum_eq_zero fun k' _ => by
      rw [coeff_single_single, ite_eq_right fun h : _ ∧ _ => hl h.1, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp only [coeff_single_single, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    ite_and]

end HeadMatrix

section BlocksNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The row-sum bound read on the action**: in the maximum norm, an operator `T` on `ι → V`
with `(T v) i = ∑ j, A i j (v j)` has `‖T‖ ≤ B` when `0 ≤ B` and `∑ j, ‖A i j‖ ≤ B` for every
row `i`. -/
theorem opNorm_le_of_apply_eq_sum (T : (ι → V) →L[𝕜] (ι → V)) (A : ι → ι → V →L[𝕜] V)
    (hT : ∀ v i, T v i = ∑ j, A i j (v j)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, ∑ j, ‖A i j‖ ≤ B) : ‖T‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB0 fun v =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg v))).2 fun i => by
      rw [hT]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ((A i j).le_opNorm (v j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg v)

end BlocksNorm

section SymbolDiagonal

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- **The diagonal of a matrix symbol** `d : M → Matrix ι ι 𝕜` with bounded entries:
`(D_d a) i = ∑ j, D_{d i j} (a j)`, where `D_{d i j}` is the diagonal operator of the entry
`n ↦ d n i j`. -/
def diagCLM (d : M → Matrix ι ι 𝕜) (hd : ∀ i j, BddAbove (Set.range fun n => ‖d n i j‖)) :
    (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (WeightedLp.diagCLM (E := E) (p := p) (fun n => d n i j) (hd i j)).comp
      (ContinuousLinearMap.proj j)

omit [FiberTrivialization 𝕜 M E] in
/-- The components of `D_d a`: `(D_d a) i = ∑ j, D_{d i j} (a j)`. -/
theorem diagCLM_apply (d : M → Matrix ι ι 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖d n i j‖)) (a : ι → WeightedLp M E p) (i : ι) :
    diagCLM d hd a i =
      ∑ j, WeightedLp.diagCLM (E := E) (p := p) (fun n => d n i j) (hd i j) (a j) := by
  simp only [diagCLM, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The matrix diagonal acts mode by mode: `coeff ((D_d a) i) n = ∑ j, d n i j * coeff (a j) n`. -/
theorem coeff_diagCLM (d : M → Matrix ι ι 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖d n i j‖)) (a : ι → WeightedLp M E p) (i : ι)
    (n : M) : coeff (diagCLM d hd a i) n = ∑ j, d n i j * coeff (a j) n := by
  rw [diagCLM_apply, ← coeffCLM_apply, map_sum]
  simp only [coeffCLM_apply, WeightedLp.coeff_diagCLM]

end SymbolDiagonal

section SymbolDiagonalNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- **The row-sum bound of a matrix diagonal** in the maximum norm: entrywise bounds
`‖d n i j‖ ≤ C i j` for every mode `n`, with `0 ≤ C i j`, and row sums `∑ j, C i j ≤ B`, `0 ≤ B`,
give `‖D_d‖ ≤ B`. -/
theorem norm_diagCLM_le (d : M → Matrix ι ι 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖d n i j‖)) {C : ι → ι → ℝ} {B : ℝ}
    (hC : ∀ n i j, ‖d n i j‖ ≤ C i j) (hC0 : ∀ i j, 0 ≤ C i j) (hB : ∀ i, ∑ j, C i j ≤ B)
    (hB0 : 0 ≤ B) : ‖diagCLM (E := E) (p := p) d hd‖ ≤ B := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun a =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg _))).2 fun i => ?_
  rw [diagCLM_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => C i j * ‖a‖)
    fun j _ => ?_).trans ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (WeightedLp.norm_diagCLM_le _ _ (fun n => hC n i j) (hC0 i j))
        (norm_le_pi_norm a j) (norm_nonneg _) (hC0 i j))
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _)

/-- **The row-sum bound of a matrix diagonal on one element**: entrywise bounds
`‖d n i j‖ ≤ C i j` for every mode `n`, with `0 ≤ C i j`, and `∑ j, C i j ‖a j‖ ≤ B` for every
row, `0 ≤ B`, give `‖D_d a‖ ≤ B`. -/
theorem norm_diagCLM_apply_le (d : M → Matrix ι ι 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖d n i j‖)) {C : ι → ι → ℝ} {B : ℝ}
    (hC : ∀ n i j, ‖d n i j‖ ≤ C i j) (hC0 : ∀ i j, 0 ≤ C i j) (a : ι → WeightedLp M E p)
    (hB : ∀ i, ∑ j, C i j * ‖a j‖ ≤ B) (hB0 : 0 ≤ B) : ‖diagCLM d hd a‖ ≤ B := by
  classical
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun i => ?_
  rw [diagCLM_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hB i))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (WeightedLp.norm_diagCLM_le _ _ (fun n => hC n i j) (hC0 i j)) (norm_nonneg _))

end SymbolDiagonalNorm

section Projections

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
variable (F : Finset M)

/-- **The head projection of the product**: `P_F` in every component. -/
def headProj : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  ContinuousLinearMap.piMap fun _ => WeightedLp.headProj (𝕜 := 𝕜) (E := E) (p := p) F

/-- **The tail projection of the product**: `Q_F` in every component. -/
def tailProj : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  ContinuousLinearMap.piMap fun _ => WeightedLp.tailProj (𝕜 := 𝕜) (E := E) (p := p) F

omit [FiberTrivialization 𝕜 M E] in
@[simp] theorem headProj_apply (x : ι → WeightedLp M E p) (i : ι) :
    headProj (𝕜 := 𝕜) F x i = WeightedLp.headProj (𝕜 := 𝕜) F (x i) := rfl

omit [FiberTrivialization 𝕜 M E] in
@[simp] theorem tailProj_apply (x : ι → WeightedLp M E p) (i : ι) :
    tailProj (𝕜 := 𝕜) F x i = WeightedLp.tailProj (𝕜 := 𝕜) F (x i) := rfl

/-- `Q_F = I − P_F` on the product. -/
theorem tailProj_eq_id_sub_headProj :
    tailProj (𝕜 := 𝕜) (E := E) (p := p) (ι := ι) F =
      ContinuousLinearMap.id 𝕜 _ - headProj (𝕜 := 𝕜) F :=
  ContinuousLinearMap.ext fun x => funext fun i => by
    rw [tailProj_apply, WeightedLp.tailProj_eq_id_sub_headProj]
    rfl

/-- `P_F ∘ P_F = P_F` on the product. -/
theorem headProj_comp_headProj :
    headProj (𝕜 := 𝕜) (E := E) (p := p) (ι := ι) F ∘L headProj F = headProj F :=
  ContinuousLinearMap.ext fun x => funext fun i =>
    DFunLike.congr_fun (WeightedLp.headProj_comp_headProj (𝕜 := 𝕜) (E := E) (p := p) F) (x i)

/-- **The head range of the product is finite-dimensional**: it lies in the product of the head
ranges of the components, each finite-dimensional (`finiteDimensional_range_headProj`). -/
theorem finiteDimensional_range_headProj [Finite ι] :
    FiniteDimensional 𝕜
      (LinearMap.range (headProj (ι := ι) (𝕜 := 𝕜) (E := E) (p := p) F).toLinearMap) := by
  have := WeightedLp.finiteDimensional_range_headProj (𝕜 := 𝕜) (E := E) (p := p) F
  let R := LinearMap.range (WeightedLp.headProj (𝕜 := 𝕜) (E := E) (p := p) F).toLinearMap
  let φ : (ι → R) →ₗ[𝕜] (ι → WeightedLp M E p) :=
    LinearMap.pi fun i => R.subtype ∘ₗ LinearMap.proj i
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range φ) ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨fun i => ⟨WeightedLp.headProj (𝕜 := 𝕜) F (y i), LinearMap.mem_range.2 ⟨y i, rfl⟩⟩, rfl⟩

end Projections

section HeadDiag

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
variable (F : Finset M) (μ : M → Matrix ι ι 𝕜)

/-- **The head diagonal of a matrix symbol** `Λ_F = D_{1_F μ}`: the matrix diagonal of the
symbol `μ` restricted to the head `F`. -/
def headDiag : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  diagCLM (fun n => Matrix.of fun i j => (F : Set M).indicator (fun n => μ n i j) n)
    fun i j => NormHelpers.bddAbove_norm_indicator_finset F fun n => μ n i j

/-- `Λ_F` in coordinates: `coeff ((Λ_F a) i) n = 1_{n ∈ F} ∑ j, μ n i j * coeff (a j) n`. -/
theorem coeff_headDiag (a : ι → WeightedLp M E p) (i : ι) (n : M) :
    coeff (headDiag F μ a i) n = if n ∈ F then ∑ j, μ n i j * coeff (a j) n else 0 := by
  refine (coeff_diagCLM _ _ a i n).trans ?_
  simp only [Matrix.of_apply, Set.indicator_apply, Finset.mem_coe]
  split_ifs
  · rfl
  · simp only [zero_mul, Finset.sum_const_zero]

/-- `Λ_F` has its range in the head: `P_F Λ_F = Λ_F`. -/
theorem headProj_comp_headDiag :
    headProj (E := E) (p := p) F ∘L headDiag F μ = headDiag F μ :=
  ContinuousLinearMap.ext fun x => funext fun i => ext_coeff <| funext fun n => by
    rw [ContinuousLinearMap.comp_apply, headProj_apply, coeff_headProj, coeff_headDiag]
    split_ifs <;> rfl

/-- `Λ_F` reads the head only: `Λ_F P_F = Λ_F`. -/
theorem headDiag_comp_headProj :
    headDiag (E := E) (p := p) F μ ∘L headProj F = headDiag F μ :=
  ContinuousLinearMap.ext fun v => funext fun i => ext_coeff (funext fun n => by
    rw [ContinuousLinearMap.comp_apply, coeff_headDiag, coeff_headDiag]
    split_ifs with hn
    · simp only [headProj_apply, coeff_headProj, hn, ↓reduceIte]
    · rfl)

end HeadDiag

section HeadBlock

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
variable (F : Finset M) (μ : M → Matrix ι ι 𝕜)
  (L : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p))

/-- **The head block of the product** `K_F = Λ_F − P_F L P_F` of a bounded interaction
operator `L`. -/
def headBlock : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  headDiag F μ - headProj F ∘L L ∘L headProj F

/-- `K_F` has its range in the head: `P_F K_F = K_F`. -/
theorem headProj_comp_headBlock : headProj F ∘L headBlock F μ L = headBlock F μ L := by
  rw [headBlock, ContinuousLinearMap.comp_sub, headProj_comp_headDiag,
    ← ContinuousLinearMap.comp_assoc, headProj_comp_headProj]

variable (A : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p))

/-- **The approximate derivative of the product** `B_F = A K_F + Q_F` with head operator `A`. -/
def blockMap : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  A ∘L headBlock F μ L + tailProj F

/-- The defect of the approximate derivative is the head defect: `I − B_F = P_F − A K_F`. -/
theorem id_sub_blockMap :
    ContinuousLinearMap.id 𝕜 _ - blockMap F μ L A = headProj F - A ∘L headBlock F μ L := by
  rw [blockMap, tailProj_eq_id_sub_headProj]
  abel

end HeadBlock

section TailSymbol

variable {𝕜 : Type*} [CommRing 𝕜] {M : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : Set M) [DecidablePred (· ∈ S)] (μ : M → Matrix ι ι 𝕜)

/-- **The tail inverse of a matrix symbol** off `S`: `d n = 0` for `n ∈ S` and the matrix
inverse `d n = (μ n)⁻¹` for `n ∉ S`. -/
def tailSymbol : M → Matrix ι ι 𝕜 := fun n => if n ∈ S then 0 else (μ n)⁻¹

variable {S μ}

theorem tailSymbol_of_mem {n : M} (hn : n ∈ S) : tailSymbol S μ n = 0 := ite_eq_left hn

theorem tailSymbol_of_notMem {n : M} (hn : n ∉ S) : tailSymbol S μ n = (μ n)⁻¹ :=
  ite_eq_right hn

/-- Off `S`, the tail inverse inverts the symbol from the left where `det μ(n)` is a unit:
`d n * μ n = 1`. -/
theorem tailSymbol_mul_of_notMem {n : M} (hn : n ∉ S) (hμ : IsUnit (μ n).det) :
    tailSymbol S μ n * μ n = 1 := by
  rw [tailSymbol_of_notMem hn, Matrix.nonsing_inv_mul _ hμ]

/-- Off `S`, the tail inverse is a unit where `det μ(n)` is a unit. -/
theorem isUnit_tailSymbol_of_notMem {n : M} (hn : n ∉ S) (hμ : IsUnit (μ n).det) :
    IsUnit (tailSymbol S μ n) := by
  rw [tailSymbol_of_notMem hn]
  exact Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det _).2 hμ)

end TailSymbol

section TailDiag

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : Set M) [DecidablePred (· ∈ S)] (μ : M → Matrix ι ι 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖tailSymbol S μ n i j‖))

/-- **The tail inverse operator** `T_S = D_d` of the tail inverse `d = tailSymbol S μ` with
bounded entries. -/
def tailDiag : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p) :=
  diagCLM (tailSymbol S μ) hd

/-- `T_S` in coordinates: `coeff ((T_S a) i) n = ∑ j, d n i j * coeff (a j) n`. -/
theorem coeff_tailDiag (a : ι → WeightedLp M E p) (i : ι) (n : M) :
    coeff (tailDiag (E := E) (p := p) S μ hd a i) n = ∑ j, tailSymbol S μ n i j * coeff (a j) n :=
  coeff_diagCLM _ _ a i n

end TailDiag

section RawZero

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Raw zeros through the head and matrix-tail solver**: let `G u` and the raw family `R u` be
related by the coefficient identity
`coeff (G u i) k = coeff (M_h (J (R u)) i) k + ∑ j, d k i j * R u j k`, where `J` realizes the head
of a raw family (`coeff (J f i) k = 1_{k ∈ F} f i k`), the projected solver `P_F M_h` is
injective on the head range (`hinj`), and the matrices `d k` vanish on `F` and are units off
`F`. Then `G u = 0 ↔ R u = 0`. The head equations give `P_F (M_h (J (R u))) = 0`, hence
`J (R u) = 0`; the remaining equations give `d k (R u · k) = 0` off `F`. No norm bound,
linearity of `J` or bound on `d` is used. -/
theorem eq_zero_iff_of_coeff_eq_headSolve (F : Finset M)
    (Mh : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p)) (d : M → Matrix ι ι 𝕜)
    {J : (ι → M → 𝕜) → (ι → WeightedLp M E p)}
    (hJ : ∀ f i k, coeff (J f i) k = if k ∈ F then f i k else 0)
    (hinj : ∀ x : ι → WeightedLp M E p, headProj (𝕜 := 𝕜) F x = x →
      headProj (𝕜 := 𝕜) F (Mh x) = 0 → x = 0)
    (hd₀ : ∀ k ∈ F, d k = 0) (hd : ∀ k ∉ F, IsUnit (d k))
    {U : Type*} {G : U → (ι → WeightedLp M E p)} {R : U → ι → M → 𝕜}
    (hG : ∀ u i k, coeff (G u i) k = coeff (Mh (J (R u)) i) k + ∑ j, d k i j * R u j k)
    (u : U) : G u = 0 ↔ R u = 0 := by
  constructor
  · intro hu
    have hA : ∀ i k, coeff (Mh (J (R u)) i) k + ∑ j, d k i j * R u j k = 0 := fun i k => by
      rw [← hG, hu, Pi.zero_apply, coeff_zero, Pi.zero_apply]
    have hP : headProj (𝕜 := 𝕜) F (J (R u)) = J (R u) :=
      funext fun i => ext_coeff <| funext fun k => by
        rw [headProj_apply, coeff_headProj, hJ]
        split_ifs <;> rfl
    have hPMJ : headProj (𝕜 := 𝕜) F (Mh (J (R u))) = 0 :=
      funext fun i => ext_coeff <| funext fun k => by
        rw [headProj_apply, coeff_headProj, Pi.zero_apply, coeff_zero, Pi.zero_apply]
        by_cases hk : k ∈ F
        · rw [ite_eq_left hk]
          have e := hA i k
          rwa [hd₀ k hk, Finset.sum_eq_zero (fun j _ => by rw [Matrix.zero_apply, zero_mul]),
            add_zero] at e
        · exact ite_eq_right hk
    have hJ0 := hinj _ hP hPMJ
    have hMJ : Mh (J (R u)) = 0 := by rw [hJ0, map_zero]
    funext i k
    by_cases hk : k ∈ F
    · have e := congrArg (fun z => coeff (z i) k) hJ0
      simp only [hJ, ite_eq_left hk, Pi.zero_apply, coeff_zero] at e
      exact e
    · have hv : (d k).mulVec (fun j => R u j k) = 0 := funext fun i => by
        have e := hA i k
        simp only [hMJ, Pi.zero_apply, coeff_zero, zero_add] at e
        exact e
      exact congrFun ((Matrix.mulVec_injective_iff_isUnit.2 (hd k hk))
        (hv.trans (Matrix.mulVec_zero _).symm)) i
  · intro hu
    have hJ0 : J 0 = 0 := funext fun i => ext_coeff <| funext fun k => by
      simp only [hJ, Pi.zero_apply, coeff_zero, ite_self]
    funext i
    refine ext_coeff <| funext fun k => ?_
    rw [hG, hu, hJ0, map_zero]
    simp only [Pi.zero_apply, coeff_zero, mul_zero, Finset.sum_const_zero, add_zero]

end RawZero

section HeadBlockRawZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => ι → WeightedLp M E p

omit [DecidableEq ι] in
/-- A finite head projection is contractive in the maximum product norm. -/
private theorem norm_piHeadProj_le (F : Finset M) :
    ‖(headProj (𝕜 := 𝕜) (E := E) (p := p) (ι := ι) F : V →L[𝕜] V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    rw [headProj_apply]
    exact (norm_headProj_apply_le F (x i)).trans (norm_le_pi_norm x i)

/-- **Raw zeros through a head defect below one**: let `G u` and the raw family `R u` be related by
the coefficient identity
`coeff (G u i) k = coeff (M_h (J (R u)) i) k + ∑ j, d k i j * R u j k` with the tail inverse
`d = tailSymbol F μ`, where `J` realizes the head of a raw family, and let `det μ(k)` be a unit
off `F`. If `‖P_F − M_h K_F‖ < 1` for the head block `K_F = headBlock F μ L` of some bounded
operator `L`, then `G u = 0 ↔ R u = 0`. The defect bound makes `P_F M_h` injective on the head
range (`eq_zero_iff_of_coeff_eq_headSolve`); `M_h` need not preserve the head. -/
theorem eq_zero_iff_of_coeff_eq_headBlock (F : Finset M) (μ : M → Matrix ι ι 𝕜)
    (Mh L : (ι → WeightedLp M E p) →L[𝕜] (ι → WeightedLp M E p))
    (hμ : ∀ k ∉ F, IsUnit (μ k).det)
    (h : ‖headProj (𝕜 := 𝕜) F - Mh ∘L headBlock F μ L‖ < 1)
    {J : (ι → M → 𝕜) → (ι → WeightedLp M E p)}
    (hJ : ∀ f i k, coeff (J f i) k = if k ∈ F then f i k else 0)
    {U : Type*} {G : U → (ι → WeightedLp M E p)} {R : U → ι → M → 𝕜}
    (hG : ∀ u i k, coeff (G u i) k =
      coeff (Mh (J (R u)) i) k + ∑ j, tailSymbol (F : Set M) μ k i j * R u j k)
    (u : U) : G u = 0 ↔ R u = 0 := by
  have := finiteDimensional_range_headProj (ι := ι) (𝕜 := 𝕜) (E := E) (p := p) F
  let P : V →L[𝕜] V := headProj (𝕜 := 𝕜) F
  have hPP : P ∘L P = P := headProj_comp_headProj F
  have hPnorm : ‖P‖ ≤ 1 := norm_piHeadProj_le (𝕜 := 𝕜) (E := E) (p := p) (ι := ι) F
  have hlt : ‖P - (P ∘L Mh) ∘L headBlock F μ L‖ < 1 := by
    have he : P - (P ∘L Mh) ∘L headBlock F μ L = P ∘L (P - Mh ∘L headBlock F μ L) := by
      rw [ContinuousLinearMap.comp_sub, hPP, ContinuousLinearMap.comp_assoc]
    rw [he]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hPnorm)).trans_lt h
  have hinj : ∀ x : V, P x = x → P (Mh x) = 0 → x = 0 :=
    fun x hx hMx => eq_zero_of_mem_of_norm_sub_comp_lt_one
      (LinearMap.range P.toLinearMap) (P := P) (M := P ∘L Mh) (K := headBlock F μ L)
      (by rintro _ ⟨w, rfl⟩; exact DFunLike.congr_fun hPP w)
      (by
        rintro _ ⟨w, rfl⟩
        exact LinearMap.mem_range.2 ⟨headBlock F μ L (P w),
          DFunLike.congr_fun (headProj_comp_headBlock F μ L) _⟩)
      hlt (LinearMap.mem_range.2 ⟨x, hx⟩) hMx
  exact eq_zero_iff_of_coeff_eq_headSolve F Mh (tailSymbol (F : Set M) μ) hJ hinj
    (fun k hk => tailSymbol_of_mem (Finset.mem_coe.2 hk))
    (fun k hk => isUnit_tailSymbol_of_notMem (fun h' => hk (Finset.mem_coe.1 h')) (hμ k hk)) hG u

end HeadBlockRawZero

end RadiiPolynomial.WeightedLp.Pi

end
