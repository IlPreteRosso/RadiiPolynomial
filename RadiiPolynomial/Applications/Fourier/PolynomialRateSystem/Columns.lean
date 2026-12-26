import RadiiPolynomial.Applications.Fourier.PolynomialSystem.Linear

/-!
# Finite-head and compensated-tail rate columns

The output symbol e may be unbounded. Only the product of the tail inverse and e is required
to have bounded entries. The finite head is evaluated before applying `Mh`. Constant columns
recover the original system preconditioner. Pointwise compensated-entry caps give tail
boundedness and, for an empty head, projected column norm bounds.
-/

open scoped ENNReal NNReal
open RadiiPolynomial RadiiPolynomial.WeightedLp

noncomputable section
namespace RadiiPolynomial.Fourier.PolynomialRateSystem

section Symbols
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {L J : ℕ}

/-- Boundedness of the compensated tail columns; neither e nor the bare tail inverse is
required to be bounded. -/
abbrev TailBound (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (e : M → Matrix (Fin L) (Fin J) 𝕜) : Prop :=
  ∀ i t, BddAbove (Set.range fun n => ‖(Pi.tailSymbol (F : Set M) μ n * e n) i t‖)

/-- A bounded bare tail inverse gives compensated-tail boundedness for any constant output
matrix, with no restriction on its entries. -/
theorem tailBound_const (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Eout : Matrix (Fin L) (Fin J) 𝕜) : TailBound F μ (fun _ => Eout) := by
  classical
  choose C hC using hd
  intro i t
  refine ⟨∑ j, C i j * ‖Eout j t‖, ?_⟩
  rintro v ⟨n, rfl⟩
  change ‖∑ j, Pi.tailSymbol (F : Set M) μ n i j * Eout j t‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC i j ⟨n, rfl⟩) (norm_nonneg _))

end Symbols

section Columns
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L J : ℕ}

local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X

/-- A constant output column acts on one physical scalar rate. -/
def constantColumn (Eout : Matrix (Fin L) (Fin J) 𝕜) (t : Fin J) : X →L[𝕜] V :=
  ContinuousLinearMap.pi fun i => Eout i t • ContinuousLinearMap.id 𝕜 X

/-- Finite-head synthesis of one possibly unbounded output-symbol column. -/
private def headColumn (F : Finset M) (e : M → Matrix (Fin L) (Fin J) 𝕜)
    (t : Fin J) : X →L[𝕜] V :=
  ContinuousLinearMap.pi fun i => WeightedLp.headDiag F (fun n => e n i t)

/-- A preconditioned rate column consists of the bounded finite-head synthesis through Mh
and the diagonal of the compensated tail product. The definition is valid at every p≥1,
including infinity. The forcing uses a separate bound on the bare tail inverse.
The implementation keeps the finite-head column private. Use `coeff_columnAX` to read its
coefficients after preconditioning and `columnAX_const` for a constant output matrix. -/
def columnAX (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh : V →L[𝕜] V) (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound F μ e)
    (t : Fin J) : X →L[𝕜] V :=
  Mh ∘L headColumn F e t + ContinuousLinearMap.pi fun i =>
    WeightedLp.diagCLM (fun n => (Pi.tailSymbol (F : Set M) μ n * e n) i t) (he i t)

/-- The physical head synthesis is the explicit finite sum of its raw scalar coordinates. -/
private theorem headColumn_apply [FiberTrivialization 𝕜 M E]
    (F : Finset M) (e : M → Matrix (Fin L) (Fin J) 𝕜) (t : Fin J) (x : X) :
    headColumn F e t x = fun i => ∑ k ∈ F, single k (e k i t * coeff x k) := by
  funext i
  apply ext_coeff
  funext n
  rw [coeff_sum_single]
  exact WeightedLp.coeff_headDiag F (fun n => e n i t) x n

/-- With a scalar frame, the column coefficients are the finite-head action plus the
compensated tail multiplier. No admissibility, completeness or determinant unit is assumed. -/
theorem coeff_columnAX [FiberTrivialization 𝕜 M E]
    (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh : V →L[𝕜] V) (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound F μ e)
    (t : Fin J) (x : X) (i : Fin L) (n : M) :
    coeff (columnAX F μ Mh e he t x i) n =
      coeff (Mh (fun j => ∑ k ∈ F, single k (e k j t * coeff x k)) i) n +
        (Pi.tailSymbol (F : Set M) μ n * e n) i t * coeff x n := by
  change coeff (Mh (headColumn F e t x) i +
    WeightedLp.diagCLM (fun n => (Pi.tailSymbol (F : Set M) μ n * e n) i t) (he i t) x) n = _
  rw [coeff_add, Pi.add_apply, WeightedLp.coeff_diagCLM, headColumn_apply]

/-- A constant head column is the head projection of its constant species column. -/
private theorem headColumn_const (F : Finset M)
    (Eout : Matrix (Fin L) (Fin J) 𝕜) (t : Fin J) :
    headColumn (E := E) (p := p) F (fun _ => Eout) t =
      Pi.headProj F ∘L constantColumn Eout t := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  apply lp.ext
  funext n
  change ((F : Set M).indicator (fun _ => Eout i t) n) • x n =
    WeightedLp.tailSymbol ((F : Set M)ᶜ) (fun _ => (1 : 𝕜)) n • (Eout i t • x n)
  rw [WeightedLp.tailSymbol_compl_one]
  by_cases hn : n ∈ F <;> simp [hn]

/-- Compensation of a constant column agrees with the original matrix tail inverse. -/
private theorem tailColumn_const (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Eout : Matrix (Fin L) (Fin J) 𝕜) (t : Fin J) :
    (ContinuousLinearMap.pi fun i => WeightedLp.diagCLM (E := E) (p := p)
      (fun n => (Pi.tailSymbol (F : Set M) μ n * Eout) i t)
      (tailBound_const F μ hd Eout i t)) =
      Pi.tailDiag (F : Set M) μ hd ∘L constantColumn Eout t := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply, Pi.tailDiag, Pi.diagCLM_apply]
  change (∑ j, Pi.tailSymbol (F : Set M) μ n i j * Eout j t) • x n =
    ((∑ j, WeightedLp.diagCLM (fun n => Pi.tailSymbol (F : Set M) μ n i j) (hd i j)
      (Eout j t • x)) : X) n
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  change (Pi.tailSymbol (F : Set M) μ n i j * Eout j t) • x n =
    Pi.tailSymbol (F : Set M) μ n i j • (Eout j t • x n)
  rw [mul_smul]

/-- The index-dependent construction recovers the original bounded-inverse preconditioner
when the output symbol is constant. This operator identity needs no scalar frame. -/
theorem columnAX_const (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : V →L[𝕜] V) (Eout : Matrix (Fin L) (Fin J) 𝕜) (t : Fin J) :
    columnAX F μ Mh (fun _ => Eout) (tailBound_const F μ hd Eout) t =
      PolynomialSystem.AX F μ hd Mh ∘L constantColumn Eout t := by
  rw [columnAX, headColumn_const, tailColumn_const, PolynomialSystem.AX,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]

end Columns
/-! ### Projected column bounds from scalar entries -/

section Symbols
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {L J : ℕ}

/-- Pointwise entry caps supply TailBound. Positivity of the caps is unnecessary here. -/
theorem tailBound_of_le (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (e : M → Matrix (Fin L) (Fin J) 𝕜) (B : Fin L → Fin J → ℝ)
    (hB : ∀ n i t, ‖(Pi.tailSymbol (F : Set M) μ n * e n) i t‖ ≤ B i t) : TailBound F μ e :=
  fun i t => ⟨B i t, Set.forall_mem_range.2 fun n => hB n i t⟩

end Symbols

section Norms
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L J : ℕ}

local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X

omit [DecidableEq M] in
/-- The existing physical lp norm comparison gives the upper diagonal estimate without a
scalar frame (the library's exact diagonal norm theorem also proves its lower bound). -/
private theorem norm_diagCLM_le_entries (d : M → 𝕜)
    (hd : BddAbove (Set.range fun n => ‖d n‖)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n, ‖d n‖ ≤ B) : ‖diagCLM (E := E) (p := p) d hd‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB0
  intro x
  exact (memℓp_norm_le_of_le_comp Function.injective_id x (fun n => d n • x n) hB0
    (fun n => (norm_smul_le (d n) (x n)).trans
      (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)))).2

/-- Suppose e has head entry cap H in column t, and its compensated tail has cap T in output
row i. The projected column is then bounded by the row norm of Mh times H, plus T. The head
symbol acts before Mh; neither the full e nor the bare inverse is assumed bounded. -/
private theorem projected_columnAX_le (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh : V →L[𝕜] V) (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound F μ e)
    (i : Fin L) (t : Fin J) {H T : ℝ} (hH0 : 0 ≤ H) (hT0 : 0 ≤ T)
    (hhead : ∀ j n, n ∈ F → ‖e n j t‖ ≤ H)
    (htail : ∀ n, ‖(Pi.tailSymbol (F : Set M) μ n * e n) i t‖ ≤ T) :
    ‖(ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L columnAX F μ Mh e he t‖ ≤
      ‖(ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L Mh‖ * H + T := by
  let Hcol : X →L[𝕜] V := ContinuousLinearMap.pi fun j => headDiag F (fun n => e n j t)
  have hh (j : Fin L) : ‖(headDiag F (fun n => e n j t) : X →L[𝕜] X)‖ ≤ H := by
    apply norm_diagCLM_le_entries _ _ hH0
    intro n
    by_cases hn : n ∈ F
    · simpa only [Set.indicator_apply, Finset.mem_coe, hn, ↓reduceIte] using hhead j n hn
    · simp only [Set.indicator_apply, Finset.mem_coe, hn, ↓reduceIte, norm_zero]
      exact hH0
  have hHcol : ‖Hcol‖ ≤ H := ContinuousLinearMap.norm_pi_le_of_le hh hH0
  have hshape : (ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L columnAX F μ Mh e he t =
      ((ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L Mh) ∘L Hcol +
        diagCLM (fun n => (Pi.tailSymbol (F : Set M) μ n * e n) i t) (he i t) := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [hshape]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_diagCLM_le_entries _ _ hT0 htail))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hHcol (norm_nonneg _))

/-- For an empty head, pointwise compensated entry caps alone bound every projected column.
The head operator may be arbitrary; no bound on it is input by the consumer. -/
theorem projected_columnAX_empty_le [Nonempty M] (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh : V →L[𝕜] V) (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound (∅ : Finset M) μ e)
    (B : Fin L → Fin J → ℝ)
    (hB : ∀ n i t, ‖(Pi.tailSymbol (∅ : Set M) μ n * e n) i t‖ ≤ B i t)
    (i : Fin L) (t : Fin J) :
    ‖(ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L columnAX ∅ μ Mh e he t‖ ≤ B i t := by
  have hB0 : ∀ i t, 0 ≤ B i t := fun i t =>
    (norm_nonneg _).trans (hB (Classical.choice ‹Nonempty M›) i t)
  simpa only [mul_zero, zero_add] using
    projected_columnAX_le (∅ : Finset M) μ Mh e he i t (H := 0)
      (by norm_num) (hB0 i t) (by intro j n hn; simp at hn) (fun n => hB n i t)

end Norms
end RadiiPolynomial.Fourier.PolynomialRateSystem
end
