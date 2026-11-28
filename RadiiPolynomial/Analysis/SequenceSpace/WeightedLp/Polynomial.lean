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

end Coefficients

end RadiiPolynomial.Fourier.PolynomialFace

end
