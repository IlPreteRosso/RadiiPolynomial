import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.ConvolutionAlgebra
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.FiniteBlock
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.TailDiagonal
import RadiiPolynomial.Applications.Galerkin.Face
import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Core.Transport

/-!
# Semilinear polynomial problems on a row-bounded weighted ℓᵖ space

Let `X = WeightedLp M E p` be framed over `𝕜` (`[NormedAlgebra ℝ 𝕜]`, a real normed space
compatible with the frame), let `h : RowBound m q K` be a row bound of the frame weight, and let
`A = ConvolutionAlgebra E p h` be the convolution algebra: a commutative normed real algebra for
`p ≠ ∞` over a commutative index, with norm `K ‖·‖` and unit of norm `‖1‖ = K m₀`, in general
different from `1`. The transport `toRing h : X ≃L[𝕜] A` keeps the coordinates and scales the norm
by `K`.

## The family

For a polynomial system `f : Fin L → CompPoly L` in `L` unknowns, a real normed space `V` of
physical states with the unknowns `ι₀ : V →L[ℝ] (Fin L → X)`, a linear part `L₀ : V →L[ℝ] Y`, an
outer operator `Λ : (Fin L → X) →L[ℝ] Y` and a constant `g : Y`, the map
`polyMap h L₀ Λ ι₀ f g x = L₀ x + Λ ((toRing h)⁻¹ (f (toRing h (ι₀ x)))) − g`
is the polynomial face `Galerkin.polyFace` with the lift `ringIn h L ∘ ι₀` (norm at most
`K ‖ι₀‖`) and the projection `ringOut h L` (norm at most `K⁻¹`), minus `g`. Its derivative is
`DpolyMap` (`hasFDerivAt_polyMap`).

The polynomial premise is stated in the physical norm: the physical norm has product constant
`K` (`‖x ⋆ y‖ ≤ K ‖x‖ ‖y‖`) and its unit atom has norm `m₀`, so the directional recursion of the
physical norm is `CompPoly.lipschitzBoundK K m₀`, read at the physical radii. By
`CompPoly.lipschitzBoundK_scale` it is the directional recursion `CompPoly.lipschitzBoundU` of the
ring `A` at the unit norm `K m₀` and the ring radii `K β`, `K δ`.

* **Derivative variation** (`norm_DpolyMap_sub_le`). On the physical radii `‖ι₀ b i‖ ≤ β i`,
  `‖ι₀ c i − ι₀ b i‖ ≤ δ i`, for any `N` dominating the centred differences
  `L^{K,m₀}_{f l}(β + δ) − L^{K,m₀}_{f l}(β)` of `CompPoly.lipschitzBoundK K m₀`,
  `‖DG(c) − DG(b)‖ ≤ ‖Λ‖ N ‖ι₀‖`. This is the face
  `Galerkin.norm_DpolyFace_sub_le_of_norm_one_le` on the ring `A`, whose unit norm is `K m₀`; the
  factors `K⁻¹` and `K` of the projection and the lift cancel.
* **Radii theorem** (`existsUnique_polyMap`). From `Y₀`, `Z₀`, `Z₁` in the physical norm and the
  `Z₂` premise `‖A‖ ‖Λ‖ N ‖ι₀‖ ≤ Z₂ r₀` (with `‖ι₀‖ r₀ ≤ δ i`), one application of
  `general_radii_polynomial_theorem_local` gives exactly one zero in the physical closed ball.

Both hold for any number `L` of unknowns.

## Coefficients

The raw convolution polynomial `rawEval P c` evaluates the syntax on coefficient families
`c : Fin L → M → 𝕜` with the convolution `⋆ᵣ₊` as product and `r δ₀` for a constant `r`. The
coefficients of `P` evaluated in `A` are `rawEval` of the coefficients, for every syntax
(`coeff_evalBanach`). The Jacobian of a system `f` at `x̄` in physical coordinates,
`J(x̄) = ringOut ∘ jacCLM f (ringIn x̄) ∘ ringIn` (`jacX`), has the coefficients
`coeff (J(x̄) v)_l = ∑ k, rawEval (∂_k f_l) (coeff x̄) ⋆ coeff v_k` (`coeff_jacX`).

## One unknown with a finite head and a diagonal tail

For one unknown, a finite head `F`, a symbol `μ` with bounded tail symbol `d = tailSymbol ↑F μ`, a
head matrix `M_h` and a forcing `g`, the raw map is `rawF μ P g a n = μₙ aₙ − P(a)ₙ − gₙ` with the
raw convolution polynomial `P(a) = rawEval P (fun _ => coeff a)`, and the preconditioned map is
`G a = M_h (Λ_F a − P_F N(a) − g) + Q_F a − T_F N(a)`, `N(a) = (toRing h)⁻¹ (P (toRing h a))`
(`G_apply`): the family map with `L₀ = M_h Λ_F + Q_F`, `Λ = −A_X`, `A_X = M_h P_F + T_F`, and the
constant `M_h g`. Under `supp g ⊆ F` and `μₙ ≠ 0` off `F`, `coeff (G a) = M_h (J_F (F_raw a)) + d
F_raw(a)` (`coeff_G`); with `P_F M_h = M_h` and the head defect `‖P_F − M_h K_F‖ < 1` (from
`p(r₀) < 0`) the zeros of `G` are the raw zeros, so the unique zero transports to a unique raw zero
in the physical ball (`existsUnique_rawF`). Its `Z₂` premise is the physical directional
recursion `lipschitzBoundK K m₀` of `P`. The transfer to the raw equation is stated for one
unknown.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric

noncomputable section

namespace RadiiPolynomial.Fourier.PolynomialFace

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.ConvolutionAlgebra
open MvPolyBridge

/-! ### A. The unknowns in the ring -/

section Transport

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M : Type*} [AddMonoid M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)]

variable (L : ℕ)

/-- The unknowns carried into the ring, `x ↦ (l ↦ toRing h (x l))`, as a real-linear map. -/
def ringIn : (Fin L → WeightedLp M E p) →L[ℝ] (Fin L → ConvolutionAlgebra E p h) :=
  ContinuousLinearMap.piMap fun _ =>
    (toRing (p := p) h).toContinuousLinearMap.restrictScalars ℝ

/-- The physical reading of ring values, `a ↦ (l ↦ (toRing h)⁻¹ (a l))`, as a real-linear map. -/
def ringOut : (Fin L → ConvolutionAlgebra E p h) →L[ℝ] (Fin L → WeightedLp M E p) :=
  ContinuousLinearMap.piMap fun _ =>
    (toRing (p := p) h).symm.toContinuousLinearMap.restrictScalars ℝ

variable {L}

@[simp] theorem ringIn_apply (x : Fin L → WeightedLp M E p) (l : Fin L) :
    ringIn h L x l = toRing h (x l) := rfl

@[simp] theorem ringOut_apply (a : Fin L → ConvolutionAlgebra E p h) (l : Fin L) :
    ringOut h L a l = (toRing h).symm (a l) := rfl

variable (L) in
/-- The lift scales the norm by at most `K`: `‖ringIn h L‖ ≤ K`. -/
theorem norm_ringIn_le : ‖ringIn (p := p) h L‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg (norm_nonneg _))).2 fun l => by
      rw [ringIn_apply, norm_toRing]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x l) h.nonneg

variable (L) in
/-- The projection scales the norm by at most `K⁻¹`: `‖ringOut h L‖ ≤ K⁻¹`. -/
theorem norm_ringOut_le : ‖ringOut (p := p) h L‖ ≤ K⁻¹ := by
  have hK := h.pos (FiberTrivialization.weight_ne_zero 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hK.le) fun a =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.2 hK.le) (norm_nonneg _))).2 fun l => ?_
  rw [ringOut_apply, toRing_symm_apply, ← inv_mul_cancel_left₀ hK.ne' ‖(a l).toLp‖, ← norm_def]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a l) (inv_nonneg.2 hK.le)

/-- A real multiple in the ring has the coordinates `algebraMap ℝ 𝕜 t • coeff a`. -/
theorem ringCoeff_real_smul (t : ℝ) (a : ConvolutionAlgebra E p h) :
    ConvolutionAlgebra.coeff (t • a) = algebraMap ℝ 𝕜 t • ConvolutionAlgebra.coeff a := by
  rw [ConvolutionAlgebra.coeff, toLp_smul, ← algebraMap_smul 𝕜 t a.toLp, WeightedLp.coeff_smul]
  rfl

end Transport

/-! ### B. The family map, its derivative and the derivative variation -/

/-- The centred majorant of the directional recursion with product constant `K` and unit value
`u` at the radii `β`, `β + δ` is nonnegative. -/
theorem majorant_nonneg {L : ℕ} [NeZero L] (f : Fin L → CompPoly L) {K u N : ℝ}
    {β δ : Fin L → ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hβ : ∀ i, 0 ≤ β i) (hδ : ∀ i, 0 ≤ δ i)
    (hN : ∀ l, (f l).lipschitzBoundK K u (β + δ) - (f l).lipschitzBoundK K u β ≤ N) :
    0 ≤ N := by
  refine (sub_nonneg.2 ?_).trans (hN 0)
  rw [CompPoly.lipschitzBoundK_scale, CompPoly.lipschitzBoundK_scale]
  refine CompPoly.lipschitzBoundU_mono (f 0) (mul_nonneg hK hu) (fun i => ?_) fun i => ?_
  · exact mul_nonneg hK (hβ i)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hδ i)) hK

section Face

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)]
  {L : ℕ} {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The semilinear polynomial map** on the physical space `V`:
`x ↦ L₀ x + Λ ((toRing h)⁻¹ (f (toRing h (ι₀ x)))) − g`, the polynomial face with the lift
`ringIn ∘ ι₀` into the convolution algebra and the projection `ringOut`, minus a constant `g`. -/
def polyMap (L₀ : V →L[ℝ] Y) (Λ : (Fin L → WeightedLp M E p) →L[ℝ] Y)
    (ι₀ : V →L[ℝ] (Fin L → WeightedLp M E p)) (f : Fin L → CompPoly L) (g : Y) (x : V) : Y :=
  Galerkin.polyFace L₀ Λ (ringOut h L) (ringIn h L ∘L ι₀) f x - g

/-- The derivative of `polyMap`: the derivative of the polynomial face. -/
def DpolyMap (L₀ : V →L[ℝ] Y) (Λ : (Fin L → WeightedLp M E p) →L[ℝ] Y)
    (ι₀ : V →L[ℝ] (Fin L → WeightedLp M E p)) (f : Fin L → CompPoly L) (x : V) : V →L[ℝ] Y :=
  Galerkin.DpolyFace L₀ Λ (ringOut h L) (ringIn h L ∘L ι₀) f x

/-- `DpolyMap` is the derivative of `polyMap`. -/
theorem hasFDerivAt_polyMap (L₀ : V →L[ℝ] Y) (Λ : (Fin L → WeightedLp M E p) →L[ℝ] Y)
    (ι₀ : V →L[ℝ] (Fin L → WeightedLp M E p)) (f : Fin L → CompPoly L) (g : Y) (x : V) :
    HasFDerivAt (polyMap h L₀ Λ ι₀ f g) (DpolyMap h L₀ Λ ι₀ f x) x :=
  (Galerkin.hasFDerivAt_polyFace L₀ Λ (ringOut h L) (ringIn h L ∘L ι₀) f x).sub_const g

/-- **The derivative variation in the physical norm.** With the physical radii
`‖ι₀ b i‖ ≤ β i`, `‖ι₀ c i − ι₀ b i‖ ≤ δ i` and any `N` dominating the centred differences
`L^{K,m₀}_{f l}(β + δ) − L^{K,m₀}_{f l}(β)` of the physical directional recursion
`lipschitzBoundK K m₀` (product constant `K`, unit norm `m₀`), `‖DG(c) − DG(b)‖ ≤ ‖Λ‖ N ‖ι₀‖`.
By `lipschitzBoundK_scale` the premise is the directional estimate of the polynomial in the
convolution algebra at the unit norm `K m₀` and the ring radii `K β`, `K δ`. -/
theorem norm_DpolyMap_sub_le [NeZero L] (L₀ : V →L[ℝ] Y)
    (Λ : (Fin L → WeightedLp M E p) →L[ℝ] Y) (ι₀ : V →L[ℝ] (Fin L → WeightedLp M E p))
    (f : Fin L → CompPoly L) {c b : V} {β δ : Fin L → ℝ} {N : ℝ}
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖ι₀ b i‖ ≤ β i) (hcb : ∀ i, ‖ι₀ c i - ι₀ b i‖ ≤ δ i) :
    ‖DpolyMap h L₀ Λ ι₀ f c - DpolyMap h L₀ Λ ι₀ f b‖ ≤ ‖Λ‖ * N * ‖ι₀‖ := by
  have hK := h.pos (FiberTrivialization.weight_ne_zero 0)
  have hu' : ‖(1 : ConvolutionAlgebra E p h)‖ ≤ K * FiberTrivialization.weight (E := E) 0 :=
    ConvolutionAlgebra.norm_one.le
  have hN' : ∀ l, (f l).lipschitzBoundU (K * FiberTrivialization.weight (E := E) 0)
      (K • β + K • δ) - (f l).lipschitzBoundU (K * FiberTrivialization.weight (E := E) 0)
      (K • β) ≤ N := fun l => by
    rw [← smul_add, ← CompPoly.lipschitzBoundK_scale, ← CompPoly.lipschitzBoundK_scale]
    exact hN l
  have hb' : ∀ i, ‖(ringIn h L ∘L ι₀) b i‖ ≤ (K • β) i := fun i => by
    rw [ContinuousLinearMap.comp_apply, ringIn_apply, norm_toRing, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb i) hK.le
  have hcb' : ∀ i, ‖(ringIn h L ∘L ι₀) c i - (ringIn h L ∘L ι₀) b i‖ ≤ (K • δ) i := fun i => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ringIn_apply,
      ringIn_apply, ← map_sub, norm_toRing, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hcb i) hK.le
  have hN0 : 0 ≤ N := majorant_nonneg f hK.le (FiberTrivialization.weight_nonneg 0)
    (fun i => (norm_nonneg _).trans (hb i)) (fun i => (norm_nonneg _).trans (hcb i)) hN
  have hι : ‖ringIn h L ∘L ι₀‖ ≤ K * ‖ι₀‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_ringIn_le h L) (norm_nonneg _))
  refine (Galerkin.norm_DpolyFace_sub_le_of_norm_one_le L₀ Λ (ringOut h L) (ringIn h L ∘L ι₀) f
    hu' hN' hb' hcb').trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_ringOut_le h L) (norm_nonneg _)) hN0) hι (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hK.le)) hN0)).trans_eq ?_
  field_simp

/-- **The radii theorem of the family**: exactly one zero of the semilinear polynomial map in the
physical closed ball of radius `r₀`, from `Y₀`, `Z₀`, `Z₁` in the physical norm and the `Z₂`
premise of the derivative variation `norm_DpolyMap_sub_le` (the physical directional recursion
`lipschitzBoundK K m₀` at the physical radii `β`, `β + δ`, with `‖ι₀‖ r₀ ≤ δ i`), through the
local general radii theorem. -/
theorem existsUnique_polyMap [CompleteSpace V] [NeZero L] (L₀ : V →L[ℝ] Y)
    (Λ : (Fin L → WeightedLp M E p) →L[ℝ] Y) (ι₀ : V →L[ℝ] (Fin L → WeightedLp M E p))
    (f : Fin L → CompPoly L) (g : Y) {xBar : V} {A : Y →L[ℝ] V} {A_dagger : V →L[ℝ] Y}
    {Y₀ Z₀ Z₁ Z₂ r₀ N : ℝ} {β δ : Fin L → ℝ} (hr₀ : 0 < r₀)
    (hY₀ : ‖A (polyMap h L₀ Λ ι₀ f g xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ V - A ∘L A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A ∘L (A_dagger - DpolyMap h L₀ Λ ι₀ f xBar)‖ ≤ Z₁)
    (hN : ∀ l, (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (β + δ) -
      (f l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) β ≤ N)
    (hb : ∀ i, ‖ι₀ xBar i‖ ≤ β i) (hδ : ∀ i, ‖ι₀‖ * r₀ ≤ δ i)
    (hZ₂ : ‖A‖ * (‖Λ‖ * N * ‖ι₀‖) ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0)
    (hA : Function.Injective A) :
    ∃! x ∈ closedBall xBar r₀, polyMap h L₀ Λ ι₀ f g x = 0 := by
  refine general_radii_polynomial_theorem_local hr₀ hY₀ hZ₀ hZ₁ (fun c hc => ?_)
    (fun x _ => (hasFDerivAt_polyMap h L₀ Λ ι₀ f g x).hasFDerivWithinAt) hrad hA
  have hcb : ∀ i, ‖ι₀ c i - ι₀ xBar i‖ ≤ δ i := fun i => by
    rw [← Pi.sub_apply, ← map_sub]
    exact (norm_le_pi_norm _ i).trans ((ι₀.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hc) (norm_nonneg _)).trans
        (hδ i)))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_DpolyMap_sub_le h L₀ Λ ι₀ f hN hb hcb) (norm_nonneg _)).trans hZ₂)

end Face

/-! ### C. Coefficients of a polynomial evaluated in the ring -/

section RawEval

variable {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜] {M : Type*} [AddMonoid M]
  [DecidableEq M] {L : ℕ}

/-- **The raw convolution polynomial**: `P` evaluated on coefficient families `c : Fin L → M → 𝕜`,
with the convolution `⋆ᵣ₊` as product, `r δ₀` for a constant `r` and the real scalar action. -/
def rawEval : CompPoly L → (Fin L → M → 𝕜) → M → 𝕜
  | .C r, _ => Pi.single 0 (algebraMap ℝ 𝕜 ((r : ℚ) : ℝ))
  | .X i, c => c i
  | .add P Q, c => rawEval P c + rawEval Q c
  | .sub P Q, c => rawEval P c - rawEval Q c
  | .mul P Q, c => rawEval P c ⋆ᵣ₊ rawEval Q c
  | .neg P, c => -rawEval P c
  | .smul r P, c => algebraMap ℝ 𝕜 ((r : ℚ) : ℝ) • rawEval P c

end RawEval

section Coefficients

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}

/-- **The coefficients of a polynomial evaluated in the ring** are the raw convolution polynomial
of the coefficients, for every syntax (`coeff_mul`, `coeff_one`). -/
theorem coeff_evalBanach (P : CompPoly L) (a : Fin L → ConvolutionAlgebra E p h) :
    ConvolutionAlgebra.coeff (P.evalBanach a) =
      rawEval P (fun i => ConvolutionAlgebra.coeff (a i)) := by
  induction P with
  | C r =>
    change ConvolutionAlgebra.coeff (algebraMap ℝ _ ((r : ℚ) : ℝ)) = _
    rw [Algebra.algebraMap_eq_smul_one, ringCoeff_real_smul, ConvolutionAlgebra.coeff_one,
      ← Pi.single_smul', smul_eq_mul, mul_one]
    rfl
  | X i => rfl
  | add P Q hP hQ =>
    change ConvolutionAlgebra.coeff (P.evalBanach a + Q.evalBanach a) = _
    rw [ConvolutionAlgebra.coeff, toLp_add, WeightedLp.coeff_add]
    exact congrArg₂ (· + ·) hP hQ
  | sub P Q hP hQ =>
    change ConvolutionAlgebra.coeff (P.evalBanach a - Q.evalBanach a) = _
    rw [ConvolutionAlgebra.coeff, toLp_sub, WeightedLp.coeff_sub]
    exact congrArg₂ (· - ·) hP hQ
  | mul P Q hP hQ =>
    change ConvolutionAlgebra.coeff (P.evalBanach a * Q.evalBanach a) = _
    rw [coeff_mul, hP, hQ]
    rfl
  | neg P hP =>
    change ConvolutionAlgebra.coeff (-P.evalBanach a) = _
    rw [ConvolutionAlgebra.coeff, toLp_neg, ← zero_sub, WeightedLp.coeff_sub,
      WeightedLp.coeff_zero, zero_sub]
    exact congrArg Neg.neg hP
  | smul r P hP =>
    change ConvolutionAlgebra.coeff (((r : ℚ) : ℝ) • P.evalBanach a) = _
    rw [ringCoeff_real_smul, hP]
    rfl

/-- **The Jacobian of a polynomial system in physical coordinates**:
`J(x̄) = ringOut h L ∘ jacCLM f (ringIn h L x̄) ∘ ringIn h L`, real-linear on `Fin L → X`. -/
def jacX (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p) :
    (Fin L → WeightedLp M E p) →L[ℝ] (Fin L → WeightedLp M E p) :=
  ringOut h L ∘L (CompPoly.jacCLM f (ringIn h L xBar) ∘L ringIn h L)

/-- **The Jacobian by coefficients**: the `l`-th component of `J(x̄) v` has the coefficients
`∑ k, rawEval (∂_k f_l) (coeff x̄) ⋆ coeff v_k`. -/
theorem coeff_jacX (f : Fin L → CompPoly L) (xBar v : Fin L → WeightedLp M E p) (l : Fin L) :
    coeff (jacX h f xBar v l) =
      ∑ k, rawEval ((f l).pderiv k) (fun i => coeff (xBar i)) ⋆ᵣ₊ coeff (v k) := by
  change ConvolutionAlgebra.coeff (CompPoly.jacCLM f (ringIn h L xBar) (ringIn h L v) l) = _
  rw [CompPoly.jacCLM_apply, ConvolutionAlgebra.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ConvolutionAlgebra.coeff_mul, CompPoly.jacobian, Matrix.of_apply, coeff_evalBanach]
  rfl

end Coefficients

/-! ### D. One unknown with a finite head and a diagonal tail -/

section HeadTail

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : Finset M) (μ : M → 𝕜) (hd : BddAbove (Set.range fun k => ‖tailSymbol (F : Set M) μ k‖))
  (Mh : WeightedLp M E p →L[𝕜] WeightedLp M E p)

variable [NormedAlgebra ℝ 𝕜] in
/-- **The raw map** `F_raw(a)ₙ = μₙ aₙ − P(a)ₙ − gₙ`, with the raw convolution polynomial
`P(a) = rawEval P (fun _ => coeff a)` (raw codomain `M → 𝕜`). -/
def rawF (P : CompPoly 1) (g a : WeightedLp M E p) (n : M) : 𝕜 :=
  μ n * coeff a n - rawEval P (fun _ => coeff a) n - coeff g n

/-- The outer operator `A_X = M_h P_F + T_F` of the head matrix and the tail-inverse diagonal. -/
def AX : WeightedLp M E p →L[𝕜] WeightedLp M E p :=
  Mh ∘L headProj (𝕜 := 𝕜) F + tailDiag (F : Set M) μ hd

/-- The linear part `M_h Λ_F + Q_F`. -/
def linPart : WeightedLp M E p →L[𝕜] WeightedLp M E p :=
  Mh ∘L headDiag F μ + tailProj (𝕜 := 𝕜) F

end HeadTail

section OneUnknown

variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedSpace ℝ (WeightedLp M E p)]

/-- The physical unknown as a one-component family. -/
def asFamily : WeightedLp M E p →L[ℝ] (Fin 1 → WeightedLp M E p) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _

end OneUnknown

section Raw

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommMonoid M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)]
  (F : Finset M) (μ : M → 𝕜) (hd : BddAbove (Set.range fun k => ‖tailSymbol (F : Set M) μ k‖))
  (Mh : WeightedLp M E p →L[𝕜] WeightedLp M E p)

/-- The physical reading of a polynomial `P` of one unknown: `(toRing h)⁻¹ (P (toRing h a))`. -/
def polyTerm (P : CompPoly 1) (a : WeightedLp M E p) : WeightedLp M E p :=
  (toRing h).symm (P.evalBanach fun _ => toRing h a)

/-- The coefficients of `polyTerm` are the raw convolution polynomial of the coefficients. -/
theorem coeff_polyTerm (P : CompPoly 1) (a : WeightedLp M E p) :
    coeff (polyTerm h P a) = rawEval P (fun _ => coeff a) :=
  coeff_evalBanach h P fun _ => toRing h a

/-- **The preconditioned map** `G(a) = M_h (Λ_F a − P_F N(a) − g) + Q_F a − T_F N(a)` with
`N(a) = polyTerm h P a`: the family map `polyMap` with `L₀ = M_h Λ_F + Q_F`, `Λ = −A_X`, the
unknown `a` and the constant `M_h g`. -/
def G (P : CompPoly 1) (g : WeightedLp M E p) : WeightedLp M E p → WeightedLp M E p :=
  polyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-(((AX F μ hd Mh).restrictScalars ℝ).comp (ContinuousLinearMap.proj 0))) asFamily
    (fun _ => P) (Mh g)

/-- The derivative of `G`. -/
def DG (P : CompPoly 1) (a : WeightedLp M E p) : WeightedLp M E p →L[ℝ] WeightedLp M E p :=
  DpolyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-(((AX F μ hd Mh).restrictScalars ℝ).comp (ContinuousLinearMap.proj 0))) asFamily
    (fun _ => P) a

/-- `DG` is the derivative of `G`. -/
theorem hasFDerivAt_G (P : CompPoly 1) (g a : WeightedLp M E p) :
    HasFDerivAt (G h F μ hd Mh P g) (DG h F μ hd Mh P a) a :=
  hasFDerivAt_polyMap h _ _ _ _ _ a

/-- `G` in operator form. -/
theorem G_apply (P : CompPoly 1) (g a : WeightedLp M E p) :
    G h F μ hd Mh P g a = Mh (headDiag F μ a - headProj (𝕜 := 𝕜) F (polyTerm h P a) - g) +
      tailProj (𝕜 := 𝕜) F a - tailDiag (F : Set M) μ hd (polyTerm h P a) := by
  have e : G h F μ hd Mh P g a =
      linPart F μ Mh a + -(AX F μ hd Mh (polyTerm h P a)) - Mh g := rfl
  rw [e, linPart, AX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- **The coefficient identity** `coeff (G a) = M_h (J_F (F_raw a)) + d F_raw(a)` with the head
realization `J_F f = ∑_{k ∈ F} single k (f k)` and the tail symbol `d = tailSymbol ↑F μ`
(support `supp g ⊆ F`, `μₙ ≠ 0` off `F`). -/
theorem coeff_G (P : CompPoly 1) {g : WeightedLp M E p} (hg : ∀ k ∉ F, coeff g k = 0)
    (hμ : ∀ k ∉ F, μ k ≠ 0) (a : WeightedLp M E p) (n : M) :
    coeff (G h F μ hd Mh P g a) n =
      coeff (Mh (∑ k ∈ F, single k (rawF μ P g a k))) n +
        tailSymbol (F : Set M) μ n * rawF μ P g a n := by
  have hH : headDiag F μ a - headProj (𝕜 := 𝕜) F (polyTerm h P a) - g =
      ∑ k ∈ F, single k (rawF μ P g a k) :=
    ext_coeff <| funext fun k => by
      rw [coeff_sum_single, coeff_sub, coeff_sub, Pi.sub_apply, Pi.sub_apply, coeff_headDiag,
        coeff_headProj, coeff_polyTerm]
      by_cases hk : k ∈ F
      · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, rawF]
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, hg k hk, sub_zero, sub_zero]
  rw [G_apply, hH, coeff_sub, WeightedLp.coeff_add, Pi.sub_apply, Pi.add_apply, coeff_tailProj,
    coeff_tailDiag, coeff_polyTerm]
  by_cases hn : n ∈ F
  · rw [ite_eq_left hn, tailSymbol_of_mem (Finset.mem_coe.2 hn), zero_mul, zero_mul, add_zero,
      sub_zero]
  · rw [ite_eq_right hn, tailSymbol_of_notMem (fun h => hn (Finset.mem_coe.1 h)), rawF, hg n hn,
      sub_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ (hμ n hn), one_mul, add_sub_assoc]

/-- **A unique raw zero in the physical ball**, for one unknown. The zero of `G` from
`existsUnique_polyMap` (`A = id`, `A† = B_F = M_h K_F + Q_F` with the head block
`K_F = Λ_F − P_F L P_F` of any operator `L`), whose `Z₂` premise is the physical directional
recursion `lipschitzBoundK K m₀` of `P` at the physical radii `β`, `β + δ`, transferred to the raw
equation: `p(r₀) < 0` gives
`‖P_F − M_h K_F‖ < 1`, hence head injectivity of `M_h`, and the coefficient identity `coeff_G`
makes the zeros of `G` exactly the raw zeros. -/
theorem existsUnique_rawF [CompleteSpace (WeightedLp M E p)] (P : CompPoly 1)
    {g : WeightedLp M E p} (Lc : WeightedLp M E p →L[𝕜] WeightedLp M E p)
    (hPM : headProj (𝕜 := 𝕜) F ∘L Mh = Mh) (hg : ∀ k ∉ F, coeff g k = 0)
    (hμ : ∀ k ∉ F, μ k ≠ 0) {xBar : WeightedLp M E p} {Y₀ Z₀ Z₁ Z₂ r₀ N β δ Λb : ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G h F μ hd Mh P g xBar‖ ≤ Y₀)
    (hZ₀ : ‖headProj (𝕜 := 𝕜) F - Mh ∘L headBlock F μ Lc‖ ≤ Z₀)
    (hZ₁ : ‖DG h F μ hd Mh P xBar - (blockMap F μ Lc Mh).restrictScalars ℝ‖ ≤ Z₁)
    (hN : P.lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (fun _ => β + δ) -
      P.lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (fun _ => β) ≤ N)
    (hb : ‖xBar‖ ≤ β) (hδ : r₀ ≤ δ) (hAX : ‖AX F μ hd Mh‖ ≤ Λb) (hZ₂ : Λb * N ≤ Z₂ * r₀)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0) :
    ∃! a ∈ closedBall xBar r₀, rawF μ P g a = 0 := by
  have hK := h.pos (FiberTrivialization.weight_ne_zero 0)
  have hN' : ∀ l : Fin 1, ((fun _ => P) l).lipschitzBoundK K
      (FiberTrivialization.weight (E := E) 0) ((fun _ => β) + fun _ => δ) -
      ((fun _ => P) l).lipschitzBoundK K (FiberTrivialization.weight (E := E) 0) (fun _ => β) ≤
        N := fun _ => hN
  have hN0 : 0 ≤ N := majorant_nonneg (fun _ => P) hK.le (FiberTrivialization.weight_nonneg 0)
    (fun _ => (norm_nonneg _).trans hb) (fun _ => hr₀.le.trans hδ) hN'
  have hΛb : 0 ≤ Λb := (norm_nonneg _).trans hAX
  have hι : ‖(asFamily : WeightedLp M E p →L[ℝ] _)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl
  have hπ : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → WeightedLp M E p) →L[ℝ] _)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact norm_le_pi_norm x 0
  have hΛ : ‖-(((AX F μ hd Mh).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj 0 : (Fin 1 → WeightedLp M E p) →L[ℝ] _))‖ ≤ Λb := by
    rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ?_ hπ (norm_nonneg _)
      hΛb).trans_eq (mul_one _))
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact hAX
  have hZ₀' : ‖ContinuousLinearMap.id ℝ (WeightedLp M E p) -
      (ContinuousLinearMap.id ℝ _).comp ((blockMap F μ Lc Mh).restrictScalars ℝ)‖ ≤ Z₀ := by
    have e : ContinuousLinearMap.id ℝ (WeightedLp M E p) -
        (ContinuousLinearMap.id ℝ _).comp ((blockMap F μ Lc Mh).restrictScalars ℝ) =
        (ContinuousLinearMap.id 𝕜 _ - blockMap F μ Lc Mh).restrictScalars ℝ :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [e, ContinuousLinearMap.norm_restrictScalars, id_sub_blockMap]
    exact hZ₀
  have hZ₁' : ‖(ContinuousLinearMap.id ℝ (WeightedLp M E p)).comp
      ((blockMap F μ Lc Mh).restrictScalars ℝ - DG h F μ hd Mh P xBar)‖ ≤ Z₁ := by
    rw [ContinuousLinearMap.id_comp, norm_sub_rev]
    exact hZ₁
  have hZ₂' : ‖ContinuousLinearMap.id ℝ (WeightedLp M E p)‖ *
      (‖-(((AX F μ hd Mh).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj 0 : (Fin 1 → WeightedLp M E p) →L[ℝ] _))‖ * N *
        ‖(asFamily : WeightedLp M E p →L[ℝ] _)‖) ≤ Z₂ * r₀ := by
    refine (mul_le_mul ContinuousLinearMap.norm_id_le (mul_le_mul (mul_le_mul_of_nonneg_right hΛ
      hN0) hι (norm_nonneg _) (mul_nonneg hΛb hN0)) (by positivity) zero_le_one).trans ?_
    rw [one_mul, mul_one]
    exact hZ₂
  have hG := existsUnique_polyMap h ((linPart F μ Mh).restrictScalars ℝ)
    (-(((AX F μ hd Mh).restrictScalars ℝ).comp (ContinuousLinearMap.proj 0))) asFamily
    (fun _ => P) (Mh g) (xBar := xBar) (A := ContinuousLinearMap.id ℝ _)
    (A_dagger := (blockMap F μ Lc Mh).restrictScalars ℝ) (β := fun _ => β) (δ := fun _ => δ) hr₀
    (by rw [ContinuousLinearMap.id_apply]; exact hY₀) hZ₀' hZ₁'
    hN' (fun _ => hb) (fun _ => (mul_le_of_le_one_left hr₀.le hι).trans hδ) hZ₂' hrad
    Function.injective_id
  have hlt : ‖headProj (𝕜 := 𝕜) F - Mh ∘L headBlock F μ Lc‖ < 1 := by
    have hY0 : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
    have hZ10 : 0 ≤ Z₁ := (norm_nonneg _).trans hZ₁
    have h1 := general_radii_poly_neg_implies_Z_lt_one hY0 hr₀ hrad
    simp only [Z_bound_general] at h1
    linarith [(mul_nonneg hΛb hN0).trans hZ₂]
  have hinj := eq_zero_of_headProj_eq_of_norm_lt_one F
    (by rw [← ContinuousLinearMap.comp_assoc, headProj_comp_headBlock]) hlt
  refine existsUnique_zero_transport (IsometryEquiv.refl _) (fun a => ?_) hG
  exact (eq_zero_iff_of_coeff_eq_headSolve F Mh (tailSymbol (F : Set M) μ)
    (J := fun f => ∑ k ∈ F, single k (f k)) (fun f k => coeff_sum_single F f k)
    (by rw [← ContinuousLinearMap.comp_assoc, hPM]) hinj
    (fun k hk => tailSymbol_of_mem (Finset.mem_coe.2 hk))
    (fun k hk => by
      rw [tailSymbol_of_notMem (fun h => hk (Finset.mem_coe.1 h))]
      exact inv_ne_zero (hμ k hk))
    (fun a k => coeff_G h F μ hd Mh P hg hμ a k) a).symm

end Raw

end RadiiPolynomial.Fourier.PolynomialFace

end
