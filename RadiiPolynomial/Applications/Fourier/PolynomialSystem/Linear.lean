import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.ProductHead
import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Core.Transport

/-!
# Linear head/tail operators and transport of raw zeros

The preconditioner `AX` and linear part `linPart` act on a finite product of framed weighted
ℓᵖ spaces. Their coefficient identity transports a physical zero to a raw coefficient zero
using an invertible matrix tail and a head defect below one. The finite head solver need
not preserve the head: its projection to the head is injective there.

The local endpoint `existsUnique_raw_of_variation` accepts a bound on the actual derivative
variation, independently of polynomial syntax or a particular majorant producer.
-/

open scoped ENNReal NNReal
open Metric

noncomputable section
namespace RadiiPolynomial.Fourier.PolynomialSystem
open RadiiPolynomial RadiiPolynomial.WeightedLp

section HeadTail

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
  (hd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set M) μ n i j‖))
  (Mh : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p))

/-- **The preconditioner** `A_X = M_h P_F + T_F` of the head operator and the tail inverse. -/
def AX : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p) :=
  Mh ∘L Pi.headProj F + Pi.tailDiag (F : Set M) μ hd

/-- The linear part `M_h Λ_F + Q_F`. -/
def linPart : (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p) :=
  Mh ∘L Pi.headDiag F μ + Pi.tailProj F

end HeadTail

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

section NormTransport
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
local notation "V" => Fin L → WeightedLp M E p

/-- A finite head projection is contractive in the maximum product norm. -/
private theorem norm_piHeadProj_le (F : Finset M) :
    ‖(Pi.headProj (𝕜 := 𝕜) (E := E) (p := p) (ι := Fin L) F : V →L[𝕜] V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    rw [Pi.headProj_apply]
    exact (norm_headProj_apply_le F (x i)).trans (norm_le_pi_norm x i)

/-- A unique G-zero transports to a unique raw zero from the coefficient identity, tail
invertibility and head defect < 1. Mh need not preserve the finite head. -/
theorem existsUnique_raw_of_existsUnique_G (F : Finset M)
    (μ : M → Matrix (Fin L) (Fin L) 𝕜) (Mh : V →L[𝕜] V) (Lc : V →L[𝕜] V)
    {G : V → V} {R : V → Fin L → M → 𝕜} {xBar : V} {r : ℝ}
    (hμ : ∀ k ∉ F, IsUnit (μ k).det)
    (hlt : ‖Pi.headProj (𝕜 := 𝕜) F - Mh ∘L Pi.headBlock F μ Lc‖ < 1)
    (hcoeff : ∀ a i n, coeff (G a i) n =
      coeff (Mh (fun j => ∑ k ∈ F, single k (R a j k)) i) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n i j * R a j n)
    (hG : ∃! a ∈ closedBall xBar r, G a = 0) :
    ∃! a ∈ closedBall xBar r, R a = 0 := by
  have := Pi.finiteDimensional_range_headProj (ι := Fin L) (𝕜 := 𝕜) (E := E) (p := p) F
  let P : V →L[𝕜] V := Pi.headProj (𝕜 := 𝕜) F
  have hPP : P ∘L P = P := Pi.headProj_comp_headProj F
  have hPnorm : ‖P‖ ≤ 1 := norm_piHeadProj_le (𝕜 := 𝕜) (E := E) (p := p) (L := L) F
  have hlt' : ‖P - (P ∘L Mh) ∘L Pi.headBlock F μ Lc‖ < 1 := by
    have he : P - (P ∘L Mh) ∘L Pi.headBlock F μ Lc =
        P ∘L (P - Mh ∘L Pi.headBlock F μ Lc) := by
      rw [ContinuousLinearMap.comp_sub, hPP, ContinuousLinearMap.comp_assoc]
    rw [he]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hPnorm)).trans_lt hlt
  have hinj : ∀ x : V, P x = x → P (Mh x) = 0 → x = 0 :=
    fun x hx hMx => eq_zero_of_mem_of_norm_sub_comp_lt_one
      (LinearMap.range P.toLinearMap) (P := P) (M := P ∘L Mh) (K := Pi.headBlock F μ Lc)
      (by rintro _ ⟨w, rfl⟩; exact DFunLike.congr_fun hPP w)
      (by
        rintro _ ⟨w, rfl⟩
        exact LinearMap.mem_range.2 ⟨Pi.headBlock F μ Lc (P w),
          DFunLike.congr_fun (Pi.headProj_comp_headBlock F μ Lc) _⟩)
      hlt' (LinearMap.mem_range.2 ⟨x, hx⟩) hMx
  refine existsUnique_zero_transport (IsometryEquiv.refl _) (fun a => ?_) hG
  exact (Pi.eq_zero_iff_of_coeff_eq_headSolve F Mh (Pi.tailSymbol (F : Set M) μ)
    (J := fun f i => ∑ k ∈ F, single k (f i k)) (fun f i k => coeff_sum_single F (f i) k)
    hinj (fun k hk => Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk))
    (fun k hk => Pi.isUnit_tailSymbol_of_notMem (fun h' => hk (Finset.mem_coe.1 h')) (hμ k hk))
    hcoeff a).symm

end NormTransport

section Local
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)]
local notation "X" => WeightedLp M E p
local notation "V" => Fin L → X

/-- A local radii certificate for any map `G` with the head/tail coefficient identity
`hcoeff` for a raw residual `R`. The derivative variation on the ball is supplied directly. -/
theorem existsUnique_raw_of_variation [CompleteSpace X]
    (F : Finset M) (μ : M → Matrix (Fin L) (Fin L) 𝕜)
    (Mh Lc : V →L[𝕜] V) (G : V → V) (DG : V → V →L[ℝ] V) (R : V → Fin L → M → 𝕜)
    (hμ : ∀ n ∉ F, IsUnit (μ n).det)
    (hcoeff : ∀ a i n, coeff (G a i) n =
      coeff (Mh (fun j => ∑ k ∈ F, single k (R a j k)) i) n +
        ∑ j, Pi.tailSymbol (F : Set M) μ n i j * R a j n)
    {xBar : V} {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ} (hr : 0 < r₀)
    (hder : ∀ a ∈ closedBall xBar r₀, HasFDerivWithinAt G (DG a) (closedBall xBar r₀) a)
    (hY₀ : ‖G xBar‖ ≤ Y₀)
    (hZ₀ : ‖Pi.headProj F - Mh ∘L Pi.headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG xBar - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hvar : ∀ a ∈ closedBall xBar r₀, ‖DG a - DG xBar‖ ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, R a = 0 := by
  have hZ₀' : ‖ContinuousLinearMap.id ℝ V - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₀ := by
    have h : ContinuousLinearMap.id ℝ V - (Pi.blockMap F μ Lc Mh).restrictScalars ℝ =
        (ContinuousLinearMap.id 𝕜 V - Pi.blockMap F μ Lc Mh).restrictScalars ℝ := by
      ext v i
      rfl
    rw [h, ContinuousLinearMap.norm_restrictScalars, Pi.id_sub_blockMap]
    exact hZ₀
  have hex : ∃! a ∈ closedBall xBar r₀, G a = 0 := by
    apply general_radii_polynomial_theorem_local (f := G) (Df := DG) (xBar := xBar)
      (A := ContinuousLinearMap.id ℝ V) (A_dagger := (Pi.blockMap F μ Lc Mh).restrictScalars ℝ)
      (Z₂ := fun _ => Z₂) hr hY₀ (by simpa using hZ₀') (by simpa [norm_sub_rev] using hZ₁)
      (by simpa using hvar) hder hrad Function.injective_id
  have hprod : 0 ≤ Z₂ * r₀ := (norm_nonneg _).trans (hvar xBar (mem_closedBall_self hr.le))
  have hsmall := general_radii_poly_neg_implies_Z_lt_one ((norm_nonneg _).trans hY₀) hr hrad
  simp only [Z_bound_general] at hsmall
  have hz1 := (norm_nonneg _).trans hZ₁
  exact existsUnique_raw_of_existsUnique_G F μ Mh Lc hμ
    (hZ₀.trans_lt (by linarith)) hcoeff hex

end Local

end RadiiPolynomial.Fourier.PolynomialSystem
end
