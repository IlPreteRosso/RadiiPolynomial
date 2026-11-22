import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.ProductHead
import RadiiPolynomial.Applications.Fourier.PolynomialFace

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
realization `J_F r = (i ↦ ∑_{k ∈ F} single k (r i k))` (`coeff_G`): on the head the forcing enters
through `P_F g`, off the head through `−T_F g`. When `M_h` maps the head into itself,
`P_F M_h P_F = M_h P_F`, and `p(r₀) < 0` (which forces the head defect `‖P_F − M_h K_F‖ < 1`),
the zeros of `G` are the zeros of `rawF`, so the radii theorem of the family transfers to exactly
one zero of the coefficient equations in the closed ball of radius `r₀` (`existsUnique_rawF`).
The row bound, `p ≠ ∞`, the real structure of `X` and `L ≠ 0` enter only through the family map
and its radii theorem.

## The steps of a consumer

* **The derivative.** With the Jacobian `J(x̄)` of the system in physical coordinates
  (`PolynomialFace.jacX`), `DG(x̄) = (M_h Λ_F + Q_F) − A_X J(x̄)` (`DG_eq_sub_jacX`), and for every
  interaction operator `L_c`, `DG(x̄) − B_F = −A_X (J(x̄) − L_c) − (T_F L_c + M_h P_F L_c Q_F)`
  (`DG_sub_blockMap`); for an exact Jacobian `J(x̄) = L_c` only the tail part remains
  (`DG_sub_blockMap_of_jacX_eq`).
* **The residual.** Where `rawF(x̄)` vanishes on the head, `G x̄` is the tail inverse of the
  residual (`coeff_G_of_rawF_head_eq_zero`, `G_eq_tailDiag_of_rawF_head_eq_zero`).
* **A head operator acting on the head as a head diagonal**, `M_h P_F = Λ_F(m)`: the head is
  invariant (`headProj_comp_comp_headProj`), `A_X` is the matrix diagonal of the symbol equal to
  `m` on the head and to the tail inverse off it (`headTailSymbol`, `AX_eq_diagCLM`), and `‖A_X‖`
  is bounded by the row sums of entry bounds (`norm_AX_le_of_comp_headProj`).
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

/-- **The preconditioner** `A_X = M_h P_F + T_F` of the head operator and the tail inverse. -/
def AX : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p) :=
  Mh ∘L Pi.headProj F + Pi.tailDiag (F : Set M) μ hd

/-- The linear part `M_h Λ_F + Q_F`. -/
def linPart : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p) :=
  Mh ∘L Pi.headDiag F μ + Pi.tailProj F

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

/-! ### Shared physical head/tail coefficient transport -/

section Coefficients
variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}

local notation "V" => Fin L → WeightedLp M E p

/-- For physical vectors N, g and a, expand the common head/tail preconditioned expression.
No polynomial structure, convolution admissibility or tail invertibility is needed. -/
theorem linPart_sub_AX_apply (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : V →L[𝕜] V) (N g a : V) :
    linPart F μ Mh a - AX F μ hd Mh (N + g) =
      Mh (Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F N - Pi.headProj (𝕜 := 𝕜) F g) +
        Pi.tailProj (𝕜 := 𝕜) F a -
        Pi.tailDiag (F : Set M) μ hd (N + g) := by
  simp only [linPart, AX, add_apply, ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

variable [FiberTrivialization 𝕜 M E]

/-- Let R be the raw residual of arbitrary physical vectors N, g and a, and let the symbol
be invertible off F. Then the head/tail expansion of `linPart a − AX (N + g)` has the
head-solve plus tail coefficient identity. The nonlinear term need not be polynomial
or differentiable. -/
theorem coeff_linPart_sub_AX (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : V →L[𝕜] V) (N g a : V) (R : Fin L → M → 𝕜)
    (hR : ∀ i n, R i n = ∑ j, μ n i j * coeff (a j) n - coeff (N i) n - coeff (g i) n)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) (l : Fin L) (n : M) :
    coeff ((Mh (Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F N -
      Pi.headProj (𝕜 := 𝕜) F g) + Pi.tailProj (𝕜 := 𝕜) F a -
      Pi.tailDiag (F : Set M) μ hd (N + g)) l) n =
      coeff (Mh (fun i => ∑ k ∈ F, single k (R i k)) l) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n l j * R j n := by
  have hH : Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F N - Pi.headProj (𝕜 := 𝕜) F g =
      fun i => ∑ k ∈ F, single k (R i k) :=
    funext fun i => ext_coeff <| funext fun k => by
      rw [coeff_sum_single, Pi.sub_apply, Pi.sub_apply, coeff_sub, coeff_sub, Pi.sub_apply,
        Pi.sub_apply, Pi.coeff_headDiag, Pi.headProj_apply, Pi.headProj_apply, coeff_headProj,
        coeff_headProj]
      by_cases hk : k ∈ F
      · simp only [hk, ite_true, hR]
      · simp only [hk, ite_false, sub_zero]
  rw [hH, Pi.sub_apply, Pi.add_apply, coeff_sub, coeff_add,
    Pi.sub_apply, Pi.add_apply, add_sub_assoc, Pi.tailProj_apply, coeff_tailProj,
    Pi.coeff_tailDiag]
  congr 1
  by_cases hn : n ∈ F
  · simp only [Pi.tailSymbol_of_mem (Finset.mem_coe.2 hn), hn, ite_true, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, sub_zero]
  · have hn' : n ∉ (F : Set M) := fun h' => hn (Finset.mem_coe.1 h')
    have key : ∑ j, Pi.tailSymbol (F : Set M) μ n l j * (∑ m, μ n j m * coeff (a m) n) =
        coeff (a l) n := by
      have h1 := congrFun (Matrix.mulVec_mulVec (fun m => coeff (a m) n)
        (Pi.tailSymbol (F : Set M) μ n) (μ n)) l
      rw [Pi.tailSymbol_mul_of_notMem hn' (hμ n hn), Matrix.one_mulVec] at h1
      exact h1
    simp only [hR, coeff_add, Pi.add_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_eq_right hn, key]
    abel

end Coefficients

section ZeroTransport
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}

local notation "V" => Fin L → WeightedLp M E p

/-- Suppose Mh preserves the head, the symbol is invertible off F, the head defect has norm
less than one, and G has the stated head-solve/tail coefficient identity for a raw map R.
A unique zero of G in a physical ball is then a unique raw zero of R in the same ball.
No differentiability, polynomial syntax or convolution admissibility is needed. -/
theorem existsUnique_raw_of_existsUnique_G (F : Finset M)
    (μ : M → Matrix (Fin L) (Fin L) 𝕜) (Mh : V →L[𝕜] V) (Lc : V →L[𝕜] V)
    {G : V → V} {R : V → Fin L → M → 𝕜} {xBar : V} {r : ℝ}
    (hPMP : Pi.headProj (𝕜 := 𝕜) F ∘L Mh ∘L Pi.headProj (𝕜 := 𝕜) F = Mh ∘L Pi.headProj (𝕜 := 𝕜) F)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det)
    (hlt : ‖Pi.headProj (𝕜 := 𝕜) F - Mh ∘L Pi.headBlock F μ Lc‖ < 1)
    (hcoeff : ∀ a i n, coeff (G a i) n =
      coeff (Mh (fun j => ∑ k ∈ F, single k (R a j k)) i) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n i j * R a j n)
    (hG : ∃! a ∈ closedBall xBar r, G a = 0) :
    ∃! a ∈ closedBall xBar r, R a = 0 := by
  have := Pi.finiteDimensional_range_headProj (ι := Fin L) (𝕜 := 𝕜) (E := E) (p := p) F
  have hinj : ∀ x : V, Pi.headProj (𝕜 := 𝕜) F x = x → Mh x = 0 → x = 0 :=
    fun x hx hMx => eq_zero_of_mem_of_norm_sub_comp_lt_one
      (LinearMap.range (Pi.headProj (𝕜 := 𝕜) (E := E) (p := p) (ι := Fin L) F).toLinearMap)
      (P := Pi.headProj (𝕜 := 𝕜) F) (M := Mh) (K := Pi.headBlock F μ Lc)
      (by rintro _ ⟨w, rfl⟩; exact DFunLike.congr_fun (Pi.headProj_comp_headProj F) w)
      (by
        rintro _ ⟨w, rfl⟩
        exact LinearMap.mem_range.2 ⟨Pi.headBlock F μ Lc (Pi.headProj (𝕜 := 𝕜) F w),
          DFunLike.congr_fun (Pi.headProj_comp_headBlock F μ Lc) _⟩)
      hlt (LinearMap.mem_range.2 ⟨x, hx⟩) hMx
  refine existsUnique_zero_transport (IsometryEquiv.refl _) (fun a => ?_) hG
  exact (Pi.eq_zero_iff_of_coeff_eq_headSolve F Mh (Pi.tailSymbol (F : Set M) μ)
    (J := fun f i => ∑ k ∈ F, single k (f i k)) (fun f i k => coeff_sum_single F (f i) k)
    hPMP hinj (fun k hk => Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk))
    (fun k hk => Pi.isUnit_tailSymbol_of_notMem (fun h' => hk (Finset.mem_coe.1 h')) (hμ k hk))
    hcoeff a).symm

end ZeroTransport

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

/-- **A unique raw zero of the system in the physical ball.** Let `M_h` map the head into itself,
`P_F M_h P_F = M_h P_F`, let `det μ(n)` be a unit off `F`, and let the four bounds hold at the
centre `xBar`: `Y₀` for `G`, `Z₀` for the head defect `P_F − M_h K_F` of the head block
`K_F = Λ_F − P_F L_c P_F` of any interaction operator `L_c` (`Lc`), `Z₁` for `DG(xBar) − B_F` with
`B_F = M_h K_F + Q_F`, and the `Z₂` premise `Λ_b N ≤ Z₂ r₀` from `‖A_X‖ ≤ Λ_b` and the physical
directional recursion `lipschitzBoundK K m₀` of every equation at the radii `β`, `β + δ`
(`‖xBar i‖ ≤ β i`, `r₀ ≤ δ i`). If `p(r₀) < 0`, the coefficient equations `rawF μ f g a = 0` have
exactly one solution in the closed ball of radius `r₀` about `xBar`. The proof applies
`existsUnique_polyMap` with `A = id` and `A† = B_F`; `p(r₀) < 0` gives `‖P_F − M_h K_F‖ < 1`,
hence `M_h` is injective on the finite-dimensional head range, and the coefficient identity
`coeff_G` makes the zeros of `G` exactly the raw zeros. -/
theorem existsUnique_rawF [CompleteSpace (WeightedLp M E p)] [NeZero L]
    (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M E p)
    (Lc : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))
    (hPMP : Pi.headProj F ∘L Mh ∘L Pi.headProj F = Mh ∘L Pi.headProj F)
    (hμ : ∀ k ∉ F, IsUnit (μ k).det) {xBar : Fin L → WeightedLp M E p}
    {Y₀ Z₀ Z₁ Z₂ r₀ N Λb : ℝ} {β δ : Fin L → ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G h F μ hd Mh f g xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG h F μ hd Mh f xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖xBar i‖ ≤ β i) (hδ : ∀ i, r₀ ≤ δ i) (hAX : ‖AX F μ hd Mh‖ ≤ Λb)
    (hZ₂ : Λb * N ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ f g a = 0 := by
  have hK := h.pos (FiberTrivialization.weight_ne_zero 0)
  have hN0 : 0 ≤ N := PolynomialFace.majorant_nonneg f hK.le
    (FiberTrivialization.weight_nonneg 0) (fun i => (norm_nonneg _).trans (hb i))
    (fun i => hr₀.le.trans (hδ i)) hN
  have hΛb : 0 ≤ Λb := (norm_nonneg _).trans hAX
  have hι : ‖ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hΛ : ‖-((AX F μ hd Mh).restrictScalars ℝ)‖ ≤ Λb := by
    rw [norm_neg, ContinuousLinearMap.norm_restrictScalars]
    exact hAX
  have hZ₀' : ‖ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p) -
      (ContinuousLinearMap.id ℝ _).comp ((Pi.blockMap F μ Lc Mh).restrictScalars ℝ)‖ ≤ Z₀ := by
    have e : ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p) -
        (ContinuousLinearMap.id ℝ _).comp ((Pi.blockMap F μ Lc Mh).restrictScalars ℝ) =
        (ContinuousLinearMap.id 𝕜 _ - Pi.blockMap F μ Lc Mh).restrictScalars ℝ :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [e, ContinuousLinearMap.norm_restrictScalars, Pi.id_sub_blockMap]
    exact hZ₀
  have hZ₁' : ‖(ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p)).comp
      ((Pi.blockMap F μ Lc Mh).restrictScalars ℝ - DG h F μ hd Mh f xBar)‖ ≤ Z₁ := by
    rw [ContinuousLinearMap.id_comp, norm_sub_rev]
    exact hZ₁
  have hZ₂' : ‖ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p)‖ *
      (‖-((AX F μ hd Mh).restrictScalars ℝ)‖ * N *
        ‖ContinuousLinearMap.id ℝ (Fin L → WeightedLp M E p)‖) ≤ Z₂ * r₀ := by
    refine (mul_le_mul hι (mul_le_mul (mul_le_mul_of_nonneg_right hΛ hN0) hι (norm_nonneg _)
      (mul_nonneg hΛb hN0)) (by positivity) zero_le_one).trans ?_
    rw [one_mul, mul_one]
    exact hZ₂
  have hG := PolynomialFace.existsUnique_polyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-((AX F μ hd Mh).restrictScalars ℝ)) (ContinuousLinearMap.id ℝ _) f (AX F μ hd Mh g)
    (xBar := xBar) (A := ContinuousLinearMap.id ℝ _)
    (A_dagger := (Pi.blockMap F μ Lc Mh).restrictScalars ℝ) hr₀
    (by rw [ContinuousLinearMap.id_apply]; exact hY₀) hZ₀' hZ₁' hN (fun i => hb i)
    (fun i => (mul_le_of_le_one_left hr₀.le hι).trans (hδ i)) hZ₂' hrad Function.injective_id
  have hlt : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ < 1 := by
    have hY0 : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
    have hZ10 : 0 ≤ Z₁ := (norm_nonneg _).trans hZ₁
    have h1 := general_radii_poly_neg_implies_Z_lt_one hY0 hr₀ hrad
    simp only [Z_bound_general] at h1
    linarith [(mul_nonneg hΛb hN0).trans hZ₂]
  exact existsUnique_raw_of_existsUnique_G F μ Mh Lc
    (G := G h F μ hd Mh f g) (R := rawF μ f g) hPMP hμ hlt
    (fun a i k => coeff_G h F μ hd Mh f g hμ a i k) hG

end Raw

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

/-- **The head is invariant** under a head operator acting on the head as a head diagonal: if
`M_h P_F = Λ_F(m)`, then `P_F M_h P_F = M_h P_F` (the premise `hPMP` of `existsUnique_rawF`). -/
theorem headProj_comp_comp_headProj (hM : Mh ∘L Pi.headProj F = Pi.headDiag F m) :
    Pi.headProj F ∘L Mh ∘L Pi.headProj F = Mh ∘L Pi.headProj F := by
  rw [hM, Pi.headProj_comp_headDiag]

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
