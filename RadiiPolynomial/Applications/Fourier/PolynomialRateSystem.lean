import RadiiPolynomial.Applications.Fourier.PolynomialRateSystem.Columns
import RadiiPolynomial.Applications.Fourier.PolynomialRateSystem.Calculus

/-!
# Fourier polynomial rates with mode-dependent output

For each mode `n`, the matrix `e n` sends the coefficients of the `J` evaluated rates
to the `L` equations. A column of `e n` may grow like a derivative. The bound used by
the certificate concerns entries of the product of the tail inverse and that column.
On the finite head, the symbol acts before the head solver. Compensation of an unbounded
differential term by preconditioning is standard. See Figueras, Gameiro, Lessard and
de la Llave, *SIAM Journal on Applied Dynamical Systems* 16 (2017), 1070–1088, §2.1.

`existsUnique_rawF_of_variation` accepts a bound on the variation of the full
derivative. `existsUnique_rawF` obtains that bound by summing the projected column
norms against the separate polynomial majorants in each output equation.
-/

open scoped ENNReal NNReal
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge

noncomputable section
namespace RadiiPolynomial.Fourier.PolynomialRateSystem

section Readout
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X
local notation "Raw" => Fin L → M → 𝕜

/-- Read one preconditioned coefficient of an arbitrary raw array. Only its finite head
and the entries at the chosen mode enter this additive functional. -/
private def readRaw (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh : V →L[𝕜] V) (i : Fin L) (n : M) : Raw →+ 𝕜 where
  toFun u := coeff (Mh (fun j => ∑ k ∈ F, single k (u j k)) i) n +
    ∑ j, Pi.tailSymbol (F : Set M) μ n i j * u j n
  map_zero' := by
    have hz : (fun _ : Fin L => ∑ k ∈ F, (single k (0 : 𝕜) : X)) = 0 := by
      funext j
      apply ext_coeff
      funext k
      simp [coeff_sum_single]
    simp [hz]
  map_add' u v := by
    have hh : (fun j => ∑ k ∈ F, (single k ((u+v) j k) : X)) =
        (fun j => ∑ k ∈ F, single k (u j k)) + (fun j => ∑ k ∈ F, single k (v j k)) := by
      funext j
      apply ext_coeff
      funext k
      simp only [Pi.add_apply, coeff_add, coeff_sum_single]
      split <;> simp
    rw [hh, map_add]
    simp only [Pi.add_apply, coeff_add, mul_add, Finset.sum_add_distrib]
    abel

/-- The physical linear part and forcing obey the raw coefficient readout with zero
polynomial term. This specializes the existing system coefficient calculation. -/
private theorem coeff_linear_forcing (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : V →L[𝕜] V) (g a : V) (hμ : ∀ k ∉ F, IsUnit (μ k).det) (i : Fin L) (n : M) :
    coeff ((PolynomialSystem.linPart F μ Mh a - PolynomialSystem.AX F μ hd Mh g) i) n =
      readRaw F μ Mh i n (fun j k => ∑ l, μ k j l * coeff (a l) k - coeff (g j) k) := by
  let R : Raw := fun j k => ∑ l, μ k j l * coeff (a l) k - coeff (g j) k
  have hexp := PolynomialSystem.linPart_sub_AX_apply F μ hd Mh (0 : V) g a
  have hc := PolynomialSystem.coeff_linPart_sub_AX F μ hd Mh (0 : V) g a R
    (by intros; simp [R]) hμ i n
  change _ = coeff (Mh (fun j => ∑ k ∈ F, single k (R j k)) i) n + _
  rw [← hexp] at hc
  simpa only [zero_add] using hc
end Readout

section PreconditionedRates
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L J : ℕ}
local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X
local notation "Raw" => Fin L → M → 𝕜

/-- Apply the compensated columns to physical scalar rate values. The raw nonlinear output
need have no sequence-space norm. -/
private theorem coeff_preconditioned_rates (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : V →L[𝕜] V) (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound F μ e)
    (z : Fin J → X) (g a : V) (hμ : ∀ n ∉ F, IsUnit (μ n).det) (i : Fin L) (n : M) :
    coeff ((PolynomialSystem.linPart F μ Mh a -
      ∑ t, columnAX F μ Mh e he t (z t) - PolynomialSystem.AX F μ hd Mh g) i) n =
      readRaw F μ Mh i n (fun j k =>
        ∑ l, μ k j l * coeff (a l) k - ∑ t, e k j t * coeff (z t) k - coeff (g j) k) := by
  let linear : Raw := fun j k => ∑ l, μ k j l * coeff (a l) k - coeff (g j) k
  let rate : Fin J → Raw := fun t j k => e k j t * coeff (z t) k
  have raw_split : (fun j k =>
        ∑ l, μ k j l * coeff (a l) k - ∑ t, e k j t * coeff (z t) k - coeff (g j) k)
      = linear - ∑ t, rate t := by
    funext j k
    simp only [linear, rate, Pi.sub_apply, Finset.sum_apply]
    abel
  have one_col (t : Fin J) :
      coeff (columnAX F μ Mh e he t (z t) i) n = readRaw F μ Mh i n (rate t) := by
    rw [coeff_columnAX]
    change _ = coeff (Mh (fun j => ∑ k ∈ F, single k (e k j t * coeff (z t) k)) i) n +
      ∑ j, Pi.tailSymbol (F : Set M) μ n i j * (e n j t * coeff (z t) n)
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [sub_right_comm, raw_split, map_sub, map_sum, Pi.sub_apply, coeff_sub, Pi.sub_apply,
      Finset.sum_apply, coeff_sum, coeff_linear_forcing F μ hd Mh g a hμ i n]
  simp only [one_col, linear]
end PreconditionedRates

section Raw
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M : Type*} [AddMonoid M]
  [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} {L J : ℕ}
local notation "V" => Fin L → WeightedLp M E p

/-- Raw coefficient equation with an index-dependent output matrix. -/
def rawF (μ : M → Matrix (Fin L) (Fin L) 𝕜) (e : M → Matrix (Fin L) (Fin J) 𝕜)
    (rates : Fin J → CompPoly L) (g a : V) (l : Fin L) (n : M) : 𝕜 :=
  ∑ j, μ n l j * coeff (a j) n -
    ∑ t, e n l t * PolynomialFace.rawEval (rates t) (fun j => coeff (a j)) n - coeff (g l) n
end Raw

section Face
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L J : ℕ}
local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X

variable (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
  (e : M → Matrix (Fin L) (Fin J) 𝕜) (he : TailBound F μ e) (rates : Fin J → CompPoly L)

/-- The physical map uses bounded columns of the composed symbol. -/
def G (g a : V) : V :=
  mapRates (p := p) h (PolynomialSystem.linPart F μ Mh) (columnAX F μ Mh e he) rates
    (PolynomialSystem.AX F μ hd Mh g) a

/-- The physical derivative is independent of the forcing. -/
def DG (a : V) : V →L[ℝ] V :=
  DmapRates (p := p) h (PolynomialSystem.linPart F μ Mh) (columnAX F μ Mh e he) rates a

theorem hasFDerivAt_G (g a : V) :
    HasFDerivAt (G h F μ hd Mh e he rates g) (DG h F μ Mh e he rates a) a :=
  hasFDerivAt_mapRates h _ _ _ _ _

/-- Original residual on the finite head and through the tail inverse. -/
theorem coeff_G (g : V) (hμ : ∀ n ∉ F, IsUnit (μ n).det) (a : V) (i : Fin L) (n : M) :
    coeff (G h F μ hd Mh e he rates g a i) n =
      coeff (Mh (fun j => ∑ k ∈ F, single k (rawF μ e rates g a j k)) i) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n i j * rawF μ e rates g a j n := by
  change _ = readRaw F μ Mh i n (fun j k => ∑ l, μ k j l * coeff (a l) k -
    ∑ t, e k j t * PolynomialFace.rawEval (rates t) (fun l => coeff (a l)) k - coeff (g j) k)
  simpa only [G, mapRates, coeff_scalarRate] using
    coeff_preconditioned_rates F μ hd Mh e he (fun t => scalarRate h (rates t) a) g a hμ i n

/-- A certificate may supply any valid derivative-variation bound on the ball, including an
aggregate or a row-resolved estimate. The bare tail-inverse bound `hd` is used for
the preconditioned forcing `AX g`. -/
theorem existsUnique_rawF_of_variation (g : V) (Lc : V →L[𝕜] V)
    (hμ : ∀ n ∉ F, IsUnit (μ n).det) {xBar : V} {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ}
    (hr : 0 < r₀) (hY₀ : ‖G h F μ hd Mh e he rates g xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG h F μ Mh e he rates xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hvar : ∀ a ∈ closedBall xBar r₀,
      ‖DG h F μ Mh e he rates a - DG h F μ Mh e he rates xBar‖ ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ e rates g a = 0 :=
  haveI := RadiiPolynomial.WeightedLp.completeSpace_carrier (𝕜 := 𝕜) (E := E) (p := p)
  PolynomialSystem.existsUnique_raw_of_variation F μ Mh Lc
    (G h F μ hd Mh e he rates g) (DG h F μ Mh e he rates) (rawF μ e rates g) hμ
    (coeff_G h F μ hd Mh e he rates g hμ) hr
    (fun a _ => (hasFDerivAt_G h F μ hd Mh e he rates g a).hasFDerivWithinAt)
    hY₀ hZ₀ hZ₁ hvar hrad

/-- Independent rate majorants certify a unique zero of the original equations on the
physical closed ball, including when some raw output columns grow without bound.
The bare tail-inverse bound `hd` supplies the action of the preconditioner on `g`. -/
theorem existsUnique_rawF (g : V) (Lc : V →L[𝕜] V)
    (hμ : ∀ n ∉ F, IsUnit (μ n).det) {xBar : V}
    {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ} {N : Fin J → ℝ} {β : Fin L → ℝ}
    (hr : 0 < r₀) (hY₀ : ‖G h F μ hd Mh e he rates g xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG h F μ Mh e he rates xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hN : ∀ t, (rates t).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0)
      (β + fun _ => r₀) -
      (rates t).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N t)
    (hb : ∀ j, ‖xBar j‖ ≤ β j)
    (hZ₂ : ∀ i : Fin L, (∑ t, ‖(ContinuousLinearMap.proj i : V →L[𝕜] X) ∘L
      columnAX F μ Mh e he t‖ * N t) ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ e rates g a = 0 := by
  by_cases hL : L = 0
  · subst L
    exact ⟨xBar, ⟨mem_closedBall_self hr.le, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  let _ : NeZero L := ⟨hL⟩
  have hN0 (t : Fin J) : 0 ≤ N t := scalar_majorant_nonneg
    (rates t) h.nonneg (FiberTrivialization.weight_nonneg 0) (hN t)
    (fun j => (norm_nonneg _).trans (hb j)) (fun _ => hr.le)
  have hB : 0 ≤ Z₂ * r₀ := (Finset.sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (hN0 t)).trans
    (hZ₂ 0)
  apply existsUnique_rawF_of_variation h F μ hd Mh e he rates g Lc hμ hr hY₀ hZ₀ hZ₁ _ hrad
  intro a ha
  apply norm_DmapRates_sub_le h _ _ rates hN hb _ hB hZ₂
  intro j
  exact (norm_le_pi_norm (a - xBar) j).trans (by rw [← dist_eq_norm]; exact ha)

end Face

end RadiiPolynomial.Fourier.PolynomialRateSystem
end
