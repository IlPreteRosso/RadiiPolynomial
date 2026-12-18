import RadiiPolynomial.Algebra.Polynomial.CompPoly.Convolution
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Derivative
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.ConvolutionAlgebra

/-!
# Polynomial evaluation in a weighted convolution algebra

A row bound presents the convolution algebra of a framed weighted ℓᵖ state space. The maps
`ringIn` and `ringOut` transport finite tuples between the physical norm and the algebra norm.
The coefficient identity `coeff_evalBanach` identifies evaluation in the algebra with
`rawEval`. The physical Jacobian `jacX` is the algebraic Jacobian transported by those maps,
and `coeff_jacX` computes its coefficients.

The Jacobian is `𝕜`-linear: `jacXL h f x̄` is the matrix of left multiplications by the fixed
elements `c_{lk} = (∂_k f_l)(toRing h ∘ x̄)` of the convolution algebra, transported to
`Fin L → X`, and `jacX h f x̄ = (jacXL h f x̄).restrictScalars ℝ` (`jacX_eq_restrictScalars`).
Its coefficients are `coeff (jacXL v l) = ∑ k, κ_{lk} ⋆ coeff (v k)` with the kernel
`κ_{lk} = rawEval (∂_k f_l) (coeff ∘ x̄)` (`coeff_jacXL`); the column of the atom `e_{j,k}` is
`κ_{lj} ⋆ δ_k` over a commutative monoid (`coeff_jacXL_single`) and `n ↦ κ_{lj} (n - k)` over a
commutative group (`coeff_jacXL_single_sub`).

The declarations keep the namespace `RadiiPolynomial.Fourier.PolynomialFace` of their original
Fourier consumer.
-/

open scoped ENNReal NNReal DiscreteConvolution

noncomputable section

namespace RadiiPolynomial.Fourier.PolynomialFace

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.ConvolutionAlgebra
open MvPolyBridge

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

/-- **The Jacobian as a `𝕜`-linear operator**: the matrix of left multiplications by the fixed
elements `(∂_k f_l)(toRing h ∘ x̄)` of the convolution algebra, transported to `Fin L → X`. -/
def jacXL (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p) :
    (Fin L → WeightedLp M E p) →L[𝕜] (Fin L → WeightedLp M E p) :=
  ContinuousLinearMap.piMap (fun _ => (toRing (p := p) h).symm.toContinuousLinearMap) ∘L
    (ContinuousLinearMap.pi fun l => ∑ k,
      ContinuousLinearMap.mul 𝕜 (ConvolutionAlgebra E p h)
          (((f l).pderiv k).evalBanach (ringIn h L xBar)) ∘L
        ContinuousLinearMap.proj k) ∘L
    ContinuousLinearMap.piMap (fun _ => (toRing (p := p) h).toContinuousLinearMap)

/-- The physical Jacobian is the restriction of scalars of the `𝕜`-linear Jacobian. -/
theorem jacX_eq_restrictScalars (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p) :
    jacX h f xBar = (jacXL h f xBar).restrictScalars ℝ := by
  refine ContinuousLinearMap.ext fun v => funext fun l => ?_
  simp [jacX, jacXL, CompPoly.jacCLM_apply, CompPoly.jacobian]

/-- The coefficients of `jacXL`: component `l` of `J v` has the coefficients
`∑ k, rawEval (∂_k f_l) (coeff ∘ x̄) ⋆ coeff (v k)`. -/
theorem coeff_jacXL (f : Fin L → CompPoly L) (xBar v : Fin L → WeightedLp M E p) (l : Fin L) :
    coeff (jacXL h f xBar v l) =
      ∑ k, rawEval ((f l).pderiv k) (fun i => coeff (xBar i)) ⋆ᵣ₊ coeff (v k) := by
  rw [← coeff_jacX h f xBar v l, jacX_eq_restrictScalars]
  rfl

/-- The column of the atom `e_{j,k}` over a commutative monoid: its component `l` has the
coefficients of the kernel `rawEval (∂_j f_l) (coeff ∘ x̄)` convolved with the unit atom at `k`. -/
theorem coeff_jacXL_single (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p)
    (j l : Fin L) (k n : M) :
    coeff (jacXL h f xBar (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) l) n =
      (rawEval ((f l).pderiv j) (fun i => coeff (xBar i)) ⋆ᵣ₊ Pi.single k (1 : 𝕜)) n := by
  rw [coeff_jacXL, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, coeff_single]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, coeff_zero]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Coefficients

section Group

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  {M : Type*} [AddCommGroup M] [DecidableEq M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (p ≠ ∞)] {q : ℝ≥0∞} [p.HolderConjugate q] {K : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := E)) q K)
  [NormedSpace ℝ (WeightedLp M E p)] [IsScalarTower ℝ 𝕜 (WeightedLp M E p)] {L : ℕ}

/-- The column of the atom `e_{j,k}` over a commutative group: its component `l` has the
coefficients `n ↦ rawEval (∂_j f_l) (coeff ∘ x̄) (n - k)`, the kernel shifted by `k`. -/
theorem coeff_jacXL_single_sub (f : Fin L → CompPoly L) (xBar : Fin L → WeightedLp M E p)
    (j l : Fin L) (k n : M) :
    coeff (jacXL h f xBar (Pi.single j (single (E := E) (p := p) k (1 : 𝕜))) l) n =
      rawEval ((f l).pderiv j) (fun i => coeff (xBar i)) (n - k) := by
  rw [coeff_jacXL_single, DiscreteConvolution.addRingConvolution_apply_sub,
    tsum_eq_single (n - k)]
  · rw [sub_sub_cancel, Pi.single_eq_same, mul_one]
  · intro b hb
    rw [Pi.single_eq_of_ne (fun e => hb (by rw [← e, sub_sub_cancel])), mul_zero]

end Group

end RadiiPolynomial.Fourier.PolynomialFace

end
