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

## The preconditioned map

The tail inverse `d(n) = 1_{n ∉ F} μ(n)⁻¹` (`WeightedLp.Pi.tailSymbol`) with bounded entries
gives the operator `T_F` (`WeightedLp.Pi.tailDiag`), and the preconditioner is
`A_X = M_h P_F + T_F` (`AX`); it acts on every element of `Fin L → X`. With the linear part
`M_h Λ_F + Q_F` (`linPart`) and the physical reading `N(a) = (toRing h)⁻¹ (f (toRing h a))` of
the system (`polyTerm`, coefficients `rawEval`), the preconditioned map is the family map
`PolynomialFace.polyMap` with the unknowns `ι₀ = id`, the outer operator `−A_X` and the
constant `A_X g`:
`G a = M_h (Λ_F a − P_F N(a) − P_F g) + Q_F a − T_F (N(a) + g)` (`G_apply`), with derivative
`DG` (`hasFDerivAt_G`).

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

/-- `DG` is the derivative of `G`. -/
theorem hasFDerivAt_G (f : Fin L → CompPoly L) (g a : Fin L → WeightedLp M E p) :
    HasFDerivAt (G h F μ hd Mh f g) (DG h F μ hd Mh f a) a :=
  PolynomialFace.hasFDerivAt_polyMap h _ _ _ _ _ a

/-- `G` in operator form:
`G a = M_h (Λ_F a − P_F N(a) − P_F g) + Q_F a − T_F (N(a) + g)`. -/
theorem G_apply (f : Fin L → CompPoly L) (g a : Fin L → WeightedLp M E p) :
    G h F μ hd Mh f g a =
      Mh (Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F (polyTerm h f a) -
          Pi.headProj (𝕜 := 𝕜) F g) + Pi.tailProj (𝕜 := 𝕜) F a -
        Pi.tailDiag (F : Set M) μ hd (polyTerm h f a + g) := by
  have e : G h F μ hd Mh f g a =
      linPart F μ Mh a + -(AX F μ hd Mh (polyTerm h f a)) - AX F μ hd Mh g := rfl
  rw [e, linPart, AX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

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
  have hH : Pi.headDiag F μ a - Pi.headProj (𝕜 := 𝕜) F (polyTerm h f a) -
      Pi.headProj (𝕜 := 𝕜) F g = fun i => ∑ k ∈ F, single k (rawF μ f g a i k) :=
    funext fun i => ext_coeff <| funext fun k => by
      rw [coeff_sum_single, Pi.sub_apply, Pi.sub_apply, coeff_sub, coeff_sub, Pi.sub_apply,
        Pi.sub_apply, Pi.coeff_headDiag, Pi.headProj_apply, Pi.headProj_apply, coeff_headProj,
        coeff_headProj, coeff_polyTerm]
      by_cases hk : k ∈ F
      · simp only [hk, ite_true, rawF]
      · simp only [hk, ite_false, sub_zero]
  rw [G_apply, hH, Pi.sub_apply, Pi.add_apply, coeff_sub, coeff_add, Pi.sub_apply, Pi.add_apply,
    add_sub_assoc, Pi.tailProj_apply, coeff_tailProj, Pi.coeff_tailDiag]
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
    simp only [rawF, coeff_add, Pi.add_apply, coeff_polyTerm, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_eq_right hn, key]
    abel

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
  have := Pi.finiteDimensional_range_headProj (ι := Fin L) (𝕜 := 𝕜) (E := E) (p := p) F
  have hinj : ∀ x : Fin L → WeightedLp M E p, Pi.headProj F x = x → Mh x = 0 → x = 0 :=
    fun x hx hMx => eq_zero_of_mem_of_norm_sub_comp_lt_one
      (LinearMap.range (Pi.headProj (𝕜 := 𝕜) (E := E) (p := p) (ι := Fin L) F).toLinearMap)
      (P := Pi.headProj F) (M := Mh) (K := Pi.headBlock F μ Lc)
      (by rintro _ ⟨w, rfl⟩; exact DFunLike.congr_fun (Pi.headProj_comp_headProj F) w)
      (by
        rintro _ ⟨w, rfl⟩
        exact LinearMap.mem_range.2 ⟨Pi.headBlock F μ Lc (Pi.headProj F w),
          DFunLike.congr_fun (Pi.headProj_comp_headBlock F μ Lc) _⟩)
      hlt (LinearMap.mem_range.2 ⟨x, hx⟩) hMx
  refine existsUnique_zero_transport (IsometryEquiv.refl _) (fun a => ?_) hG
  exact (Pi.eq_zero_iff_of_coeff_eq_headSolve F Mh (Pi.tailSymbol (F : Set M) μ)
    (J := fun f i => ∑ k ∈ F, single k (f i k)) (fun f i k => coeff_sum_single F (f i) k)
    hPMP hinj (fun k hk => Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk))
    (fun k hk => Pi.isUnit_tailSymbol_of_notMem (fun h' => hk (Finset.mem_coe.1 h')) (hμ k hk))
    (fun a i k => coeff_G h F μ hd Mh f g hμ a i k) a).symm

end Raw

end RadiiPolynomial.Fourier.PolynomialSystem

end
