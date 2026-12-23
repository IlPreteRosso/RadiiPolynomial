import RadiiPolynomial.Applications.Fourier.PolynomialFace
import RadiiPolynomial.Applications.Fourier.PolynomialRateSystem

/-!
# Polynomial systems with one finite head and a matrix tail

Let `X = WeightedLp M E p` be framed over `𝕜` with `[NormedAlgebra ℝ 𝕜]`, and let the `L`
unknowns `a : Fin L → X` carry the maximum norm. The data are a polynomial system
`f : Fin L → CompPoly L`, a matrix symbol `μ : M → Matrix (Fin L) (Fin L) 𝕜`, a forcing
`g : Fin L → X`, one finite head `F` for all unknowns and a head operator
`M_h : (Fin L → X) →L[𝕜] (Fin L → X)`.

## The raw map

The coefficient equations are
`rawF μ f g a l n = ∑ j, μ(n)_{lj} a_{j,n} − f_l(a)_n − g_{l,n}`, with the raw convolution
polynomial `f_l(a) = rawEval (f l) (j ↦ coeff (a j))` (raw codomain `Fin L → M → 𝕜`, no
membership in `X` claimed).

Constant row mixing `S` with `μ' = S μ` and evaluated polynomial/forcing tuples `f'`, `g'`
equal to `S` applied to `f`, `g` gives `rawF μ' f' g' = S · rawF μ f g` (`rawF_rowMix`).
For injective `S`, the zero sets agree (`rawF_rowMix_zero_iff`).

## The preconditioned map

The tail inverse `d(n) = 1_{n ∉ F} μ(n)⁻¹` (`WeightedLp.Pi.tailSymbol`) with bounded entries
gives the operator `T_F` (`WeightedLp.Pi.tailDiag`), and the preconditioner is
`A_X = M_h P_F + T_F` (`AX`); it acts on every element of `Fin L → X`. With the linear part
`M_h Λ_F + Q_F` (`linPart`) and the physical reading `N(a) = (toRing h)⁻¹ (f (toRing h a))` of
the system (`polyTerm`, coefficients `rawEval`), the preconditioned map is the family map
`PolynomialFace.polyMap` with the unknowns `ι₀ = id`, the outer operator `−A_X` and the
constant `A_X g`:
`G a = M_h (Λ_F a − P_F N(a) − P_F g) + Q_F a − T_F (N(a) + g)` (`G_apply`), with derivative
`DG` (`hasFDerivAt_G`). This theorem specifies `DG` as the derivative of `G`; examples evaluate
the derivative using its Jacobian formula `DG_eq_sub_jacX`.

## Coefficients and the end theorem

Where `det μ(n)` is a unit off `F`, the tail inverse inverts the symbol from the left,
`d(n) μ(n) = 1`, and
`coeff (G a l) n = coeff (M_h (J_F (rawF a)) l) n + ∑ j, d(n)_{lj} rawF(a)_{j,n}` with the head
realization `J_F r = (i ↦ ∑_{k ∈ F} single k (r i k))` (`coeff_G`): on the head the forcing
enters through `P_F g`, off the head through `−T_F g`. When `p(r₀) < 0`, the bound
`‖P_F − M_h K_F‖ < 1` gives injectivity of the projected head solver on the head.
The system theorem specializes `PolynomialRateSystem.existsUnique_rawF_of_variation`
at the identity output matrix, using the estimate on the whole-system derivative variation.
Its unique zero satisfies the original coefficient equations in the closed radius-`r₀`
ball (`existsUnique_rawF`).
The row bound, `p ≠ ∞` and the real structure of `X` enter through polynomial evaluation
and differentiation. No nonempty-component hypothesis is required: when `L = 0`, the
coefficient space and its raw codomain each have a single element.

## The steps of a consumer

* **The derivative.** With the Jacobian `J(x̄)` of the system in physical coordinates
  (`PolynomialFace.jacX`), `DG(x̄) = (M_h Λ_F + Q_F) − A_X J(x̄)` (`DG_eq_sub_jacX`), and for every
  interaction operator `L_c`, `DG(x̄) − B_F = −A_X (J(x̄) − L_c) − (T_F L_c + M_h P_F L_c Q_F)`
  (`DG_sub_blockMap`); for an exact Jacobian `J(x̄) = L_c` only the tail part remains
  (`DG_sub_blockMap_of_jacX_eq`). At the `𝕜`-linear Jacobian `L_c = PolynomialFace.jacXL h f x̄`
  (`jacX = jacXL.restrictScalars ℝ`) the end theorem takes the `Z₁` premise on
  `‖T_F J + M_h P_F J Q_F‖` (`existsUnique_rawF_jacXL`).
* **The residual.** Where `rawF(x̄)` vanishes on the head, `G x̄` is the tail inverse of the
  residual (`coeff_G_of_rawF_head_eq_zero`, `G_eq_tailDiag_of_rawF_head_eq_zero`).
* **A head operator acting on the head as a head diagonal**, `M_h P_F = Λ_F(m)`: `A_X` is
  the matrix diagonal of the symbol equal to `m` on the head and to the tail inverse off it
  (`headTailSymbol`, `AX_eq_diagCLM`), and `‖A_X‖` is bounded by the row sums of entry bounds
  (`norm_AX_le_of_comp_headProj`).
-/

open scoped ENNReal NNReal
open Metric

noncomputable section

namespace RadiiPolynomial.Fourier.PolynomialSystem

open RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge

/-! ### The raw map and the operators -/

section HeadTail

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))

variable [NormedAlgebra ℝ 𝕜] in
/-- **The raw map of a system**: the coefficient equations
`rawF μ f g a l n = ∑ j, μ(n)_{lj} a_{j,n} − f_l(a)_n − g_{l,n}`, with the raw convolution
polynomial `f_l(a) = rawEval (f l) (j ↦ coeff (a j))` (raw codomain `Fin L → M → 𝕜`). -/
def rawF (f : Fin L → CompPoly L) (g a : Fin L → WeightedLp M E p) (l : Fin L) (n : M) : 𝕜 :=
  ∑ j, μ n l j * coeff (a j) n - PolynomialFace.rawEval (f l) (fun j => coeff (a j)) n -
    coeff (g l) n

omit [Fact (1 ≤ p)] in
variable [NormedAlgebra ℝ 𝕜] {μ} in
/-- **Congruence of the raw map**: equal symbols, rows with the same raw evaluations and
forcings with the same coefficients give the same raw map. -/
theorem rawF_congr {μ' : M → Matrix (Fin L) (Fin L) 𝕜} {f f' : Fin L → CompPoly L}
    {g g' : Fin L → WeightedLp M E p} (hμ : μ = μ')
    (hf : ∀ l (c : Fin L → M → 𝕜) n,
      PolynomialFace.rawEval (f l) c n = PolynomialFace.rawEval (f' l) c n)
    (hg : ∀ l n, coeff (g l) n = coeff (g' l) n) :
    rawF μ f g = rawF μ' f' g' := by
  funext a l n
  simp only [rawF, hμ, hf, hg]

end HeadTail

section RowMix

open scoped Matrix

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} {L : ℕ}

/-- Row mixing of the symbol, evaluated polynomial tuple and forcing mixes the raw residual.
The new polynomial tuple may be any simplified tuple with the stated evaluated coefficients. -/
theorem rawF_rowMix (S : Matrix (Fin L) (Fin L) 𝕜)
    (μ : M → Matrix (Fin L) (Fin L) 𝕜) (f f' : Fin L → CompPoly L)
    (g g' a : Fin L → WeightedLp M E p)
    (hf : ∀ i n, Fourier.PolynomialFace.rawEval (f' i) (fun j => coeff (a j)) n =
      ∑ j, S i j * Fourier.PolynomialFace.rawEval (f j) (fun k => coeff (a k)) n)
    (hg : ∀ i n, coeff (g' i) n = ∑ j, S i j * coeff (g j) n) (i : Fin L) (n : M) :
    rawF (fun n => S * μ n) f' g' a i n = ∑ j, S i j * rawF μ f g a j n := by
  have hlin : ∑ j, (S * μ n) i j * coeff (a j) n =
      ∑ j, S i j * (∑ k, μ n j k * coeff (a k) n) :=
    congrFun (Matrix.mulVec_mulVec (fun j => coeff (a j) n) S (μ n)).symm i
  simp only [rawF]
  rw [hlin, hf i n, hg i n]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Injective constant row mixing preserves the full raw zero set. No exponent bound or
convolution admissibility premise is needed for this raw coefficient identity. -/
theorem rawF_rowMix_zero_iff (S : Matrix (Fin L) (Fin L) 𝕜)
    (hS : Function.Injective S.mulVec)
    (μ : M → Matrix (Fin L) (Fin L) 𝕜) (f f' : Fin L → CompPoly L)
    (g g' a : Fin L → WeightedLp M E p)
    (hf : ∀ i n, Fourier.PolynomialFace.rawEval (f' i) (fun j => coeff (a j)) n =
      ∑ j, S i j * Fourier.PolynomialFace.rawEval (f j) (fun k => coeff (a k)) n)
    (hg : ∀ i n, coeff (g' i) n = ∑ j, S i j * coeff (g j) n) :
    rawF (fun n => S * μ n) f' g' a = 0 ↔ rawF μ f g a = 0 := by
  constructor
  · intro hz
    funext i n
    have hm : S *ᵥ (fun j => rawF μ f g a j n) = S *ᵥ 0 := by
      funext j
      rw [Matrix.mulVec_zero]
      exact (rawF_rowMix S μ f f' g g' a hf hg j n).symm.trans
        (congrFun (congrFun hz j) n)
    exact congrFun (hS hm) i
  · intro hz
    funext i n
    rw [rawF_rowMix S μ f f' g g' a hf hg, hz]
    simp

end RowMix

/-! ### The preconditioned map, its coefficients and the end theorem -/

section Raw

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))

/-- The physical reading of a polynomial system:
`N(a) = (l ↦ (toRing h)⁻¹ (f l (toRing h ∘ a)))`. -/
def polyTerm (f : Fin L → CompPoly L) (a : Fin L → WeightedLp M E p) : Fin L → WeightedLp M E p :=
  PolynomialFace.ringOut h L fun l => (f l).evalBanach (PolynomialFace.ringIn h L a)

/-- The coefficients of `polyTerm` are the raw convolution polynomials of the coefficients. -/
theorem coeff_polyTerm (f : Fin L → CompPoly L) (a : Fin L → WeightedLp M E p) (l : Fin L) :
    coeff (polyTerm h f a l) = PolynomialFace.rawEval (f l) (fun j => coeff (a j)) :=
  PolynomialFace.coeff_evalBanach h (f l) fun j => ConvolutionAlgebra.toRing h (a j)

/-- **The preconditioned map of a system**: the family map `polyMap` with the linear part
`M_h Λ_F + Q_F`, the outer operator `−A_X`, the unknowns `ι₀ = id` and the constant `A_X g`. -/
def G (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p) :
    (Fin L → WeightedLp M E p) → (Fin L → WeightedLp M E p) :=
  PolynomialFace.polyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-((AX F μ hd Mh).restrictScalars ℝ)) (ContinuousLinearMap.id ℝ _) f (AX F μ hd Mh g)

/-- The derivative of `G`. -/
def DG (f : Fin L → CompPoly L) (a : Fin L → WeightedLp M E p) :
    (Fin L → WeightedLp M E p) →L[ℝ] (Fin L → WeightedLp M E p) :=
  PolynomialFace.DpolyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-((AX F μ hd Mh).restrictScalars ℝ)) (ContinuousLinearMap.id ℝ _) f a

/-- **The derivative specification**: `DG(a)` is the Fréchet derivative of `G` at `a`.
For evaluating this derivative, examples use the Jacobian formula `DG_eq_sub_jacX`. -/
theorem hasFDerivAt_G (f : Fin L → CompPoly L) (g a : Fin L → WeightedLp M E p) :
    HasFDerivAt (G h F μ hd Mh f g) (DG h F μ hd Mh f a) a :=
  PolynomialFace.hasFDerivAt_polyMap h _ _ _ _ _ a

/-- The aggregate polynomial map has the common physical preconditioned form. -/
private theorem G_eq_linPart_sub_AX (f : Fin L → CompPoly L)
    (g a : Fin L → WeightedLp M E p) :
    G h F μ hd Mh f g a = linPart F μ Mh a - AX F μ hd Mh (polyTerm h f a + g) := by
  have e : G h F μ hd Mh f g a =
      linPart F μ Mh a + -(AX F μ hd Mh (polyTerm h f a)) - AX F μ hd Mh g := rfl
  rw [e, map_add]
  abel

/-- `G` in operator form:
`G a = M_h (Λ_F a − P_F N(a) − P_F g) + Q_F a − T_F (N(a) + g)`. -/
theorem G_apply (f : Fin L → CompPoly L) (g a : Fin L → WeightedLp M E p) :
    G h F μ hd Mh f g a =
      Mh (Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F (polyTerm h f a) -
          Pi.headProj (𝕜 := 𝕜) F g) + Pi.tailProj (𝕜 := 𝕜) F a -
        Pi.tailDiag (F : Set M) μ hd (polyTerm h f a + g) := by
  rw [G_eq_linPart_sub_AX]
  exact linPart_sub_AX_apply F μ hd Mh (polyTerm h f a) g a

/-- **The coefficient identity of a system**: where `det μ(n)` is a unit off `F`,
`coeff (G a l) n = coeff (M_h (J_F (rawF a)) l) n + ∑ j, d(n)_{lj} rawF(a)_{j,n}` with the head
realization `J_F r = (i ↦ ∑_{k ∈ F} single k (r i k))` and the tail inverse `d = tailSymbol ↑F μ`.
The forcing enters the head through `P_F g` and the tail through `−T_F g`; off `F` the identity
uses `d(n) μ(n) = 1`. -/
theorem coeff_G (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) (a : Fin L → WeightedLp M E p) (l : Fin L) (n : M) :
    coeff (G h F μ hd Mh f g a l) n =
      coeff (Mh (fun i => ∑ k ∈ F, single k (rawF μ f g a i k)) l) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n l j * rawF μ f g a j n := by
  rw [G_apply]
  exact coeff_linPart_sub_AX F μ hd Mh (polyTerm h f a) g a (rawF μ f g a)
    (by intro i n; simp only [rawF, coeff_polyTerm]) hμ l n

end Raw

section IdentityRaw
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M : Type*} [AddMonoid M]
  [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} {L : ℕ}
local notation "V" => Fin L → WeightedLp M E p

/-- At the identity output matrix, each rate contributes to its matching equation,
so the rate residual is the polynomial system residual. -/
theorem rawF_identity_output (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (f : Fin L → CompPoly L) (g a : V) :
    PolynomialRateSystem.rawF μ (fun _ => 1) f g a = PolynomialSystem.rawF μ f g a := by
  funext i n
  simp [PolynomialRateSystem.rawF, PolynomialSystem.rawF, Matrix.one_apply]

end IdentityRaw

section IdentityMaps
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X
variable (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p)) (f : Fin L → CompPoly L)

/-- At the identity output matrix, the sum of the preconditioned scalar rates is the
preconditioned polynomial tuple, giving the same physical map as the system face. -/
theorem G_identity_output (g : V) :
    PolynomialRateSystem.G h F μ hd Mh (fun _ => 1)
        (PolynomialRateSystem.tailBound_const F μ hd 1) f g =
      PolynomialSystem.G h F μ hd Mh f g := by
  funext a
  have hsum : (∑ t, PolynomialRateSystem.constantColumn (E := E) (p := p)
      (1 : Matrix (Fin L) (Fin L) 𝕜) t (PolynomialRateSystem.scalarRate h (f t) a)) =
      PolynomialSystem.polyTerm h f a := by
    funext i
    rw [Finset.sum_apply]
    have hterm (t : Fin L) : PolynomialRateSystem.constantColumn (E := E) (p := p)
        (1 : Matrix (Fin L) (Fin L) 𝕜) t (PolynomialRateSystem.scalarRate h (f t) a) i =
        if i = t then PolynomialRateSystem.scalarRate h (f t) a else 0 := by
      by_cases hi : i = t <;> simp [PolynomialRateSystem.constantColumn, Matrix.one_apply, hi]
    rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rfl
  change PolynomialSystem.linPart F μ Mh a - ∑ t, _ - PolynomialSystem.AX F μ hd Mh g = _
  simp only [PolynomialRateSystem.columnAX_const F μ hd Mh 1, ContinuousLinearMap.comp_apply]
  rw [← map_sum, hsum]
  change _ = PolynomialSystem.linPart F μ Mh a +
    (-(PolynomialSystem.AX F μ hd Mh)) (PolynomialSystem.polyTerm h f a) - PolynomialSystem.AX F μ hd Mh g
  simp [sub_eq_add_neg]

/-- The derivative of the rate map at the identity output matrix is the derivative
of the polynomial system map. -/
theorem DG_identity_output (a : V) :
    PolynomialRateSystem.DG h F μ Mh (fun _ => 1)
        (PolynomialRateSystem.tailBound_const F μ hd 1) f a =
      PolynomialSystem.DG h F μ hd Mh f a := by
  have hnew := PolynomialRateSystem.hasFDerivAt_G h F μ hd Mh (fun _ => 1)
    (PolynomialRateSystem.tailBound_const F μ hd 1) f 0 a
  rw [G_identity_output h F μ hd Mh f] at hnew
  exact hnew.unique (PolynomialSystem.hasFDerivAt_G h F μ hd Mh f 0 a)

end IdentityMaps

section Aggregate
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))


/-- On the closed ball of radius `r₀` about `xBar`, the derivative of the preconditioned system map
varies by at most `Z₂ r₀`, from the derivative majorant `N` of every equation and the bound `Λb` of
the preconditioner. -/
theorem norm_DG_sub_le [NeZero L]
    (f : Fin L → CompPoly L) {xBar : Fin L → WeightedLp M E p}
    {Z₂ r₀ N Λb : ℝ} {β δ : Fin L → ℝ} (hr₀ : 0 < r₀)
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖xBar i‖ ≤ β i) (hδ : ∀ i, r₀ ≤ δ i) (hAX : ‖AX F μ hd Mh‖ ≤ Λb)
    (hZ₂ : Λb * N ≤ Z₂ * r₀)
    : ∀ a ∈ closedBall xBar r₀, ‖DG h F μ hd Mh f a - DG h F μ hd Mh f xBar‖ ≤ Z₂ * r₀ := by
  intro a ha
  have hN0 := PolynomialFace.majorant_nonneg f h.nonneg (FiberTrivialization.weight_nonneg 0)
    (fun i => (norm_nonneg _).trans (hb i)) (fun i => hr₀.le.trans (hδ i)) hN
  have had : ∀ i, ‖a i - xBar i‖ ≤ δ i := fun i => (norm_le_pi_norm (a - xBar) i).trans
    (by rw [← dist_eq_norm]; exact ha.trans (hδ i))
  have hbnd := PolynomialFace.norm_DpolyMap_sub_le h
    ((linPart F μ Mh).restrictScalars ℝ) (-((AX F μ hd Mh).restrictScalars ℝ))
    (ContinuousLinearMap.id ℝ _) f (c := a) (b := xBar) hN hb had
  rw [norm_neg, ContinuousLinearMap.norm_restrictScalars] at hbnd
  exact hbnd.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hAX hN0)
    ContinuousLinearMap.norm_id_le (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hAX) hN0)).trans
    (by simpa using hZ₂))

/-- The aggregate system estimate gives one raw zero in the closed radius-`r₀` ball.
Tail invertibility recovers the off-head equations. The bound on the head defect gives
injectivity of the projected head solver. At the identity output matrix the variation
of the full derivative is bounded by `Λb * N`, where `Λb` bounds the preconditioner
and `N` bounds every polynomial derivative variation. When there are no components,
the unique point of the coefficient space is the unique raw zero. -/
theorem existsUnique_rawF
    (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (Lc : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar : Fin L → WeightedLp M E p}
    {Y₀ Z₀ Z₁ Z₂ r₀ N Λb : ℝ} {β : Fin L → ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G h F μ hd Mh f g xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG h F μ hd Mh f xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0)
      (β + fun _ => r₀) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖xBar i‖ ≤ β i) (hAX : ‖AX F μ hd Mh‖ ≤ Λb)
    (hZ₂ : Λb * N ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ f g a = 0 := by
  by_cases hL : L = 0
  · subst L
    exact ⟨xBar, ⟨mem_closedBall_self hr₀.le, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  let _ : NeZero L := ⟨hL⟩
  let he := PolynomialRateSystem.tailBound_const F μ hd (1 : Matrix (Fin L) (Fin L) 𝕜)
  have hex := PolynomialRateSystem.existsUnique_rawF_of_variation h F μ hd Mh (fun _ => 1) he f g Lc
    hμ (xBar := xBar) hr₀
    (by simpa only [he, G_identity_output h F μ hd Mh f] using hY₀) hZ₀
    (by simpa only [he, DG_identity_output h F μ hd Mh f] using hZ₁)
    (by simpa only [he, DG_identity_output h F μ hd Mh f] using
      norm_DG_sub_le h F μ hd Mh f (δ := fun _ => r₀) hr₀ hN hb (fun _ => le_rfl) hAX hZ₂)
    hrad
  simpa only [rawF_identity_output] using hex

end Aggregate

/-! ### The derivative through the Jacobian and the residual on the head -/

section Steps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))

/-- **The derivative through the Jacobian**: `DG(x̄) = (M_h Λ_F + Q_F) − A_X J(x̄)` with the
Jacobian `J(x̄)` of the polynomial system in physical coordinates (`PolynomialFace.jacX`). -/
theorem DG_eq_sub_jacX (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p) :
    DG h F μ hd Mh f xBar = (linPart F μ Mh).restrictScalars ℝ -
      (AX F μ hd Mh).restrictScalars ℝ ∘L PolynomialFace.jacX h f xBar :=
  ContinuousLinearMap.ext fun v => by
    rw [sub_apply, sub_eq_add_neg]
    rfl

/-- **The derivative against the block map**, for every interaction operator `L_c`:
`DG(x̄) − B_F = −A_X (J(x̄) − L_c) − (T_F L_c + M_h P_F L_c Q_F)`. No hypothesis is needed. -/
theorem DG_sub_blockMap (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p)
    (Lc : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p)) :
    DG h F μ hd Mh f xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ =
      -((AX F μ hd Mh).restrictScalars ℝ ∘L
          (PolynomialFace.jacX h f xBar - Lc.restrictScalars ℝ)) -
        (Pi.tailDiag (F : Set M) μ hd ∘L Lc +
          Mh ∘L Pi.headProj F ∘L Lc ∘L Pi.tailProj F).restrictScalars ℝ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hQ : ∀ w : Fin L → WeightedLp M E p,
      Pi.tailProj (𝕜 := 𝕜) F w = w - Pi.headProj (𝕜 := 𝕜) F w := fun w => by
    rw [Pi.tailProj_eq_id_sub_headProj]
    rfl
  rw [DG_eq_sub_jacX]
  simp only [sub_apply, neg_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', linPart, AX, Pi.blockMap, Pi.headBlock, hQ, map_sub]
  abel

/-- **The derivative against the block map, exact Jacobian**: if `J(x̄) = L_c`, then
`DG(x̄) − B_F = −(T_F L_c + M_h P_F L_c Q_F)`. -/
theorem DG_sub_blockMap_of_jacX_eq (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p)
    (Lc : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
    (hJ : PolynomialFace.jacX h f xBar = Lc.restrictScalars ℝ) :
    DG h F μ hd Mh f xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ =
      -(Pi.tailDiag (F : Set M) μ hd ∘L Lc +
          Mh ∘L Pi.headProj F ∘L Lc ∘L Pi.tailProj F).restrictScalars ℝ := by
  rw [DG_sub_blockMap, hJ, sub_self, ContinuousLinearMap.comp_zero, neg_zero, zero_sub]

/-- **`G` where the residual vanishes on the head**: if `det μ(k)` is a unit off `F` and
`rawF(x̄)_{i,k} = 0` for every `k ∈ F`, the head realization vanishes and
`coeff (G x̄)_l n = ∑ j, d(n)_{lj} rawF(x̄)_{j,n}` with the tail inverse `d = tailSymbol ↑F μ`. -/
theorem coeff_G_of_rawF_head_eq_zero (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar : Fin L → WeightedLp M E p}
    (hF : ∀ i, ∀ k ∈ F, rawF μ f g xBar i k = 0) (l : Fin L) (n : M) :
    coeff (G h F μ hd Mh f g xBar l) n =
      ∑ j, Pi.tailSymbol (F : Set M) μ n l j * rawF μ f g xBar j n := by
  have hJ : (fun i => ∑ k ∈ F, single (E := E) (p := p) k (rawF μ f g xBar i k)) = 0 :=
    funext fun i => ext_coeff (funext fun k => by
      rw [coeff_sum_single, Pi.zero_apply, coeff_zero, Pi.zero_apply]
      split_ifs with hk
      · exact hF i k hk
      · rfl)
  rw [coeff_G h F μ hd Mh f g hμ xBar l n, hJ, map_zero, Pi.zero_apply, coeff_zero, Pi.zero_apply,
    zero_add]

/-- **`G` where the residual vanishes on the head, operator form**: if `det μ(k)` is a unit off
`F`, the raw residual at `x̄` is the coefficient family of `R` (`rawF(x̄)_i = coeff R_i`) and
`coeff R_i` vanishes on `F`, then `G x̄ = T_F R`. -/
theorem G_eq_tailDiag_of_rawF_head_eq_zero (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar R : Fin L → WeightedLp M E p}
    (hR : ∀ i, rawF μ f g xBar i = coeff (R i)) (hF : ∀ i, ∀ k ∈ F, coeff (R i) k = 0) :
    G h F μ hd Mh f g xBar = Pi.tailDiag (F : Set M) μ hd R :=
  funext fun l => ext_coeff (funext fun n => by
    rw [coeff_G_of_rawF_head_eq_zero h F μ hd Mh f g hμ (fun i k hk => by rw [hR]; exact hF i k hk),
      Pi.coeff_tailDiag]
    simp only [hR])

end Steps

section ExactJacobian

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))

/-- **A unique raw zero with the exact Jacobian**: `existsUnique_rawF` at
`L_c = J = jacXL h f x̄`, with the `Z₀` premise on `P_F − M_h K_F(J)` and the `Z₁` premise on
the `𝕜`-linear operator `T_F J + M_h P_F J Q_F`. -/
theorem existsUnique_rawF_jacXL
    (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar : Fin L → WeightedLp M E p}
    {Y₀ Z₀ Z₁ Z₂ r₀ N Λb : ℝ} {β : Fin L → ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G h F μ hd Mh f g xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ (PolynomialFace.jacXL h f xBar)‖ ≤ Z₀)
    (hZ₁ : ‖Pi.tailDiag (F : Set M) μ hd ∘L PolynomialFace.jacXL h f xBar +
      Mh ∘L Pi.headProj F ∘L PolynomialFace.jacXL h f xBar ∘L Pi.tailProj F‖ ≤ Z₁)
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0)
      (β + fun _ => r₀) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖xBar i‖ ≤ β i) (hAX : ‖AX F μ hd Mh‖ ≤ Λb)
    (hZ₂ : Λb * N ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ f g a = 0 := by
  refine existsUnique_rawF h F μ hd Mh f g (PolynomialFace.jacXL h f xBar) hμ hr₀ hY₀ hZ₀ ?_
    hN hb hAX hZ₂ hrad
  rw [DG_sub_blockMap_of_jacX_eq h F μ hd Mh f xBar _
    (PolynomialFace.jacX_eq_restrictScalars h f xBar), norm_neg,
    ContinuousLinearMap.norm_restrictScalars]
  exact hZ₁

end ExactJacobian

/-! ### A head operator acting on the head as a head diagonal -/

section HeadDiagonal

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ m : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))

/-- **The mode symbol of `A_X` for a head-diagonal head operator**: `m n` on the head `F`, the
tail inverse `tailSymbol ↑F μ n` off it. -/
def headTailSymbol (n : M) : Matrix (Fin L) (Fin L) 𝕜 :=
  if n ∈ F then m n else Pi.tailSymbol (F : Set M) μ n

include hd in
/-- The entries of `headTailSymbol` are bounded: finitely many head modes and the bounded tail
inverse. -/
theorem headTailSymbol_bdd :
    ∀ i j, BddAbove (Set.range fun n => ‖headTailSymbol F μ m n i j‖) := fun i j => by
  obtain ⟨B, hB⟩ := hd i j
  refine ⟨max B (∑ k ∈ F, ‖m k i j‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ∈ F
  · simp only [headTailSymbol, hn, ↓reduceIte]
    exact le_max_of_le_right
      (Finset.single_le_sum (f := fun k => ‖m k i j‖) (fun k _ => norm_nonneg _) hn)
  · simp only [headTailSymbol, hn, ↓reduceIte]
    exact le_max_of_le_left (hB ⟨n, rfl⟩)

variable {Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p)}

/-- **`A_X` for a head operator acting on the head as a head diagonal** is one matrix diagonal:
if `M_h P_F = Λ_F(m)`, then `A_X = D_{headTailSymbol F μ m}` (`m` on the head, the tail inverse
off it). `M_h = Λ_F(m)` is the case `Pi.headDiag_comp_headProj`. -/
theorem AX_eq_diagCLM (hM : Mh ∘L Pi.headProj F = Pi.headDiag F m) :
    AX F μ hd Mh = Pi.diagCLM (headTailSymbol F μ m) (headTailSymbol_bdd F μ m hd) := by
  rw [AX, hM]
  refine ContinuousLinearMap.ext fun v => funext fun i => ext_coeff (funext fun n => ?_)
  rw [add_apply, Pi.add_apply, coeff_add, Pi.add_apply, Pi.coeff_headDiag,
    Pi.coeff_tailDiag, Pi.coeff_diagCLM]
  by_cases hn : n ∈ F
  · simp only [hn, ↓reduceIte, headTailSymbol, Pi.tailSymbol_of_mem (Finset.mem_coe.2 hn),
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [hn, ↓reduceIte, headTailSymbol, zero_add]

end HeadDiagonal

section HeadDiagonalNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ m : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  {Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p)}

/-- **The norm of `A_X` for a head operator acting on the head as a head diagonal**: if
`M_h P_F = Λ_F(m)`, entry bounds `‖m n i j‖ ≤ C i j` on the head and
`‖tailSymbol ↑F μ n i j‖ ≤ C i j` off it, with `0 ≤ C i j`, and row sums `∑ j, C i j ≤ B`,
`0 ≤ B`, give `‖A_X‖ ≤ B`. -/
theorem norm_AX_le_of_comp_headProj (hM : Mh ∘L Pi.headProj F = Pi.headDiag F m)
    {C : Fin L → Fin L → ℝ} {B : ℝ}
    (hm : ∀ n ∈ F, ∀ i j, ‖m n i j‖ ≤ C i j)
    (ht : ∀ n ∉ F, ∀ i j, ‖Pi.tailSymbol (F : Set M) μ n i j‖ ≤ C i j)
    (hC0 : ∀ i j, 0 ≤ C i j) (hB : ∀ i, ∑ j, C i j ≤ B) (hB0 : 0 ≤ B) :
    ‖AX F μ hd Mh‖ ≤ B := by
  rw [AX_eq_diagCLM F μ m hd hM]
  refine Pi.norm_diagCLM_le _ _ (fun n i j => ?_) hC0 hB hB0
  by_cases hn : n ∈ F
  · rw [headTailSymbol, ite_eq_left hn]
    exact hm n hn i j
  · rw [headTailSymbol, ite_eq_right hn]
    exact ht n hn i j

end HeadDiagonalNorm

end RadiiPolynomial.Fourier.PolynomialSystem

end
