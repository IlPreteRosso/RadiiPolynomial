import RadiiPolynomial.Examples.Fourier.GrayScott.Numbers

/-!
# The mixed-row Gray–Scott certificate

The equations `(3R₀ + 4R₁, R₁)` have polynomial tuple `(-uv², -uv²)`.
Their exact zero-mode inverse has rows `(2, 4)` and `(-4, 0)`; its extension by the
inverse linear symbol has operator norm at most `6`. The certificate works in the
original species coordinates, with a signed real forcing amplitude.
-/

open scoped ENNReal NNReal DiscreteConvolution Matrix
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.DiscreteConvolution (addDelta addDelta_addRingConvolution')
open RadiiPolynomial.Fourier RadiiPolynomial.Fourier.PolynomialFace
open RadiiPolynomial.Fourier.PolynomialSystem

noncomputable section

namespace FourierGrayScott.Certificate

local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The frame has unit weight. -/
@[simp] theorem weight_eq (n : ℤ) : FiberTrivialization.weight (E := E) n = 1 :=
  (WeightedScalar.fiberTrivialization_weight n).trans rfl

/-- Convolution on the species space has multiplication constant one. -/
theorem rowBound : RowBound (FiberTrivialization.weight (E := E)) ∞ 1 :=
  RowBound.top_of_eq_one weight_eq

/-- The symbol after replacing the equations by `(3R₀ + 4R₁, R₁)`. -/
def μmix (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := !![-3 * σa n, -4 * σb n; 0, -σb n]

/-- Both mixed rows subtract the polynomial `-uv²`. -/
def fmix : Fin 2 → CompPoly 2 := fun _ => .neg q

/-- The mixed forcing; the original second forcing component is zero. -/
def gmix (ε : ℝ) : V := ![(3 : ℂ) • g ε 0, 0]

/-- The mixed raw equations. -/
abbrev law (ε : ℝ) (a : V) := PolynomialSystem.rawF μmix fmix (gmix ε) a

/-- The inverse Jacobian of the mixed head at the centre. -/
def headMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![2, 4; -4, 0]

/-- The finite head operator, supported at frequency zero. -/
def Mh : V →L[ℂ] V := Pi.headDiag head (fun _ => headMatrix)

/-- The exact derivative of each mixed polynomial at the homogeneous centre. -/
def Lc : V →L[ℂ] V := ContinuousLinearMap.pi fun _ =>
  (-(1 / 4) : ℂ) • ((ContinuousLinearMap.proj 0 : V →L[ℂ] X) + ContinuousLinearMap.proj 1)

/-- Every nonzero integer mode has square at least one. -/
private theorem one_le_sq {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := Int.one_le_abs hn
  have h' : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
  exact_mod_cast h'

/-- The norm of the first real symbol. -/
theorem norm_σa (n : ℤ) : ‖σa n‖ = (n : ℝ) ^ 2 + 1 / 12 := by
  have e : σa n = (((n : ℝ) ^ 2 + 1 / 12 : ℝ) : ℂ) := by
    unfold σa
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The norm of the second real symbol. -/
theorem norm_σb (n : ℤ) : ‖σb n‖ = (n : ℝ) ^ 2 + 1 / 8 := by
  have e : σb n = (((n : ℝ) ^ 2 + 1 / 8 : ℝ) : ℂ) := by
    unfold σb
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The first symbol never vanishes. -/
theorem σa_ne (n : ℤ) : σa n ≠ 0 := by
  intro h
  have hn := norm_σa n
  rw [h, norm_zero] at hn
  nlinarith [sq_nonneg (n : ℝ)]

/-- The second symbol never vanishes. -/
theorem σb_ne (n : ℤ) : σb n ≠ 0 := by
  intro h
  have hn := norm_σb n
  rw [h, norm_zero] at hn
  nlinarith [sq_nonneg (n : ℝ)]

/-- The first inverse-symbol bound away from zero. -/
theorem norm_inv_σa {n : ℤ} (hn : n ≠ 0) : ‖(σa n)⁻¹‖ ≤ 12 / 13 := by
  have h := one_le_sq hn
  rw [norm_inv, norm_σa, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The second inverse-symbol bound away from zero. -/
theorem norm_inv_σb {n : ℤ} (hn : n ≠ 0) : ‖(σb n)⁻¹‖ ≤ 8 / 9 := by
  have h := one_le_sq hn
  rw [norm_inv, norm_σb, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The explicit tail inverse of the mixed symbol. -/
theorem tailSymbol_eq (n : ℤ) :
    Pi.tailSymbol (head : Set ℤ) μmix n =
      if n = 0 then 0 else !![-(σa n)⁻¹ / 3, 4 * (σa n)⁻¹ / 3; 0, -(σb n)⁻¹] := by
  by_cases hn : n = 0
  · subst n; simp [Pi.tailSymbol]
  · rw [ite_eq_right hn, Pi.tailSymbol_of_notMem (by simpa using hn)]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [μmix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [σa_ne, σb_ne]
    ring

/-- Uniform entry bounds for the tail inverse. -/
def tailBound : Fin 2 → Fin 2 → ℝ := !![4 / 13, 16 / 13; 0, 8 / 9]

/-- The tail inverse obeys its uniform entry bounds. -/
theorem norm_tailSymbol_le (n : ℤ) (i j : Fin 2) :
    ‖Pi.tailSymbol (head : Set ℤ) μmix n i j‖ ≤ tailBound i j := by
  rw [tailSymbol_eq]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]; fin_cases i <;> fin_cases j <;> norm_num [tailBound]
  · rw [ite_eq_right hn]
    have ha := norm_inv_σa hn
    have hb := norm_inv_σb hn
    rw [norm_inv] at ha hb
    fin_cases i <;> fin_cases j <;> norm_num [tailBound, norm_div, norm_mul] <;> linarith

/-- The boundedness data required by the public system preconditioner. -/
theorem tail_bdd (i j : Fin 2) :
    BddAbove (Set.range fun n => ‖Pi.tailSymbol (head : Set ℤ) μmix n i j‖) :=
  ⟨tailBound i j, Set.forall_mem_range.2 fun n => norm_tailSymbol_le n i j⟩

/-- The mixed symbol is invertible off the finite head. -/
theorem det_unit : ∀ n ∉ head, IsUnit (μmix n).det := by
  intro n _
  simp [μmix, Matrix.det_fin_two, σa_ne, σb_ne]

/-- The head operator maps the head into itself. -/
theorem head_preserved : Pi.headProj head ∘L Mh ∘L Pi.headProj head = Mh ∘L Pi.headProj head :=
  headProj_comp_comp_headProj head (fun _ => headMatrix)
    (Pi.headDiag_comp_headProj head _)

/-- Entry bounds for the complete head-plus-tail operator. -/
def operatorBound : Fin 2 → Fin 2 → ℝ := !![2, 4; 4, 1]

/-- The full public preconditioner has bound six. -/
theorem norm_AX_le : ‖PolynomialSystem.AX head μmix tail_bdd Mh‖ ≤ 6 :=
  norm_AX_le_of_comp_headProj head μmix (fun _ => headMatrix) tail_bdd (Mh := Mh)
    (Pi.headDiag_comp_headProj head _) (C := operatorBound)
    (fun _ _ i j => by fin_cases i <;> fin_cases j <;> norm_num [headMatrix, operatorBound])
    (fun n _ i j => (norm_tailSymbol_le n i j).trans (by
      fin_cases i <;> fin_cases j <;> norm_num [tailBound, operatorBound]))
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [operatorBound])
    (fun i => by fin_cases i <;> norm_num [operatorBound, Fin.sum_univ_two]) (by norm_num)

/-- The original equations, with the polynomial term kept raw. -/
theorem raw_components (ε : ℝ) (a : V) (n : ℤ) :
    raw ε a 0 n = -(σa n * coeff (a 0) n) -
      PolynomialFace.rawEval q (fun i => coeff (a i)) n + 
      coeff (single 0 (1 / 12 : ℂ) + cosineForcing ε : X) n ∧
    raw ε a 1 n = -(σb n * coeff (a 1) n) + 
      PolynomialFace.rawEval q (fun i => coeff (a i)) n := by
  constructor
  · simp [raw, PolynomialSystem.rawF, Fin.sum_univ_two, μ, f, g]; abel
  · simp [raw, PolynomialSystem.rawF, Fin.sum_univ_two, μ, f, g, PolynomialFace.rawEval]

/-- The constant change of equation rows, leaving species coordinates unchanged. -/
private def rowMixMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![3,4;0,1]
/-- The mixed linear symbol is the same row change applied to the original symbol. -/
private theorem rowMix_symbol (n : ℤ) : μmix n = rowMixMatrix * μ n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [μmix, rowMixMatrix, μ, Matrix.mul_apply, Fin.sum_univ_two]
/-- The simplified mixed polynomial tuple realizes the same row change. -/
private theorem rowMix_poly (a : V) (i : Fin 2) (n : ℤ) :
    Fourier.PolynomialFace.rawEval (fmix i) (fun j => coeff (a j)) n =
      ∑ j, rowMixMatrix i j * Fourier.PolynomialFace.rawEval (f j) (fun k => coeff (a k)) n := by
  fin_cases i <;> simp [rowMixMatrix, fmix, f, Fourier.PolynomialFace.rawEval, Fin.sum_univ_two]
  ring
/-- The forcing tuple follows the same row change. -/
private theorem rowMix_force (ε : ℝ) (i : Fin 2) (n : ℤ) :
    coeff (gmix ε i) n = ∑ j, rowMixMatrix i j * coeff (g ε j) n := by
  fin_cases i <;> simp [rowMixMatrix, gmix, g, coeff_smul, Fin.sum_univ_two]
  ring
/-- This equation-row change is invertible, hence injective on residual vectors. -/
private theorem rowMix_injective : Function.Injective rowMixMatrix.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (by norm_num [rowMixMatrix, Matrix.det_fin_two])

/-- The generic residual transformation at the stored row change. -/
private theorem law_rowMix (ε : ℝ) (a : V) (i : Fin 2) (n : ℤ) :
    law ε a i n = ∑ j, rowMixMatrix i j * raw ε a j n := by
  change rawF μmix fmix (gmix ε) a i n = _
  rw [show μmix = fun n => rowMixMatrix * μ n from funext rowMix_symbol]
  exact PolynomialSystem.rawF_rowMix rowMixMatrix μ f fmix (g ε) (gmix ε) a
    (rowMix_poly a) (rowMix_force ε) i n

/-- The mixed rows are exactly `(3R₀ + 4R₁, R₁)`, by generic residual row mixing. -/
theorem law_components (ε : ℝ) (a : V) (n : ℤ) :
    law ε a 0 n = 3 * raw ε a 0 n + 4 * raw ε a 1 n ∧ law ε a 1 n = raw ε a 1 n := by
  constructor
  · simpa [rowMixMatrix, Fin.sum_univ_two] using law_rowMix ε a 0 n
  · simpa [rowMixMatrix, Fin.sum_univ_two] using law_rowMix ε a 1 n

/-- Injective row mixing preserves exactly the original zero set. -/
theorem law_zero_iff (ε : ℝ) (a : V) : law ε a = 0 ↔ raw ε a = 0 := by
  change rawF μmix fmix (gmix ε) a = 0 ↔ _
  rw [show μmix = fun n => rowMixMatrix * μ n from funext rowMix_symbol]
  exact PolynomialSystem.rawF_rowMix_zero_iff rowMixMatrix rowMix_injective
    μ f fmix (g ε) (gmix ε) a
    (rowMix_poly a) (rowMix_force ε)

/-- The coefficient family of the homogeneous centre. -/
def cbar : Fin 2 → ℤ → ℂ := ![Pi.single 0 (1 / 4), Pi.single 0 (1 / 2)]

/-- The physical centre has exactly the stored constant coefficients. -/
theorem coeff_xBar : (fun i => coeff (xBar i)) = cbar := by
  funext i
  fin_cases i <;> exact coeff_single _ _

/-- The original raw residual at the centre consists only of the cosine forcing. -/
theorem raw_xBar (ε : ℝ) (i : Fin 2) : raw ε xBar i = coeff ((![cosineForcing ε, 0] : V) i) := by
  funext n
  obtain ⟨e0, e1⟩ := raw_components ε xBar n
  have heval : PolynomialFace.rawEval q (fun j => coeff (xBar j)) = Pi.single 0 (1 / 16) := by
    rw [coeff_xBar]
    norm_num [q, PolynomialFace.rawEval, cbar,
      RadiiPolynomial.DiscreteConvolution.single_addRingConvolution_single]
  fin_cases i
  · change raw ε xBar 0 n = coeff (cosineForcing ε) n
    rw [e0, heval]
    simp only [xBar, Matrix.cons_val_zero, coeff_single, coeff_add, Pi.add_apply]
    by_cases hn : n = 0
    · subst n; norm_num [Pi.single_apply, σa]
    · simp [hn]
  · change raw ε xBar 1 n = coeff (0 : X) n
    rw [e1, heval]
    simp only [xBar, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_single]
    by_cases hn : n = 0
    · subst n; norm_num [Pi.single_apply, σb]
    · simp [hn]

/-- The mixed residual at the centre as an element of the physical space. -/
def Rbar (ε : ℝ) : V := ![(3 : ℂ) • cosineForcing ε, 0]

/-- The mixed residual agrees with the coefficients of Rbar. -/
theorem law_xBar (ε : ℝ) (i : Fin 2) : law ε xBar i = coeff (Rbar ε i) := by
  funext n
  obtain ⟨e0, e1⟩ := law_components ε xBar n
  fin_cases i <;> simp [e0, e1, raw_xBar, Rbar, coeff_smul]

/-- Rbar has no head coefficient. -/
theorem Rbar_head (ε : ℝ) (i : Fin 2) : ∀ n ∈ head, coeff (Rbar ε i) n = 0 := by
  intro n hn
  rw [Finset.mem_singleton.1 hn]
  fin_cases i <;> simp [Rbar, cosineForcing, coeff_single, coeff_smul]

/-- The first mixed residual has norm at most three times the amplitude. -/
theorem norm_Rbar_zero (ε : ℝ) : ‖Rbar ε 0‖ ≤ 3 * |ε| := by
  change ‖(3 : ℂ) • cosineForcing ε‖ ≤ _
  rw [norm_smul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (norm_cosineForcing_le_unit (p := 1) ε)
    (by norm_num : (0 : ℝ) ≤ 3)

/-- Y₀: only the tail inverse acts on the centre residual. -/
theorem norm_G_le (ε : ℝ) :
    ‖PolynomialSystem.G rowBound head μmix tail_bdd Mh fmix (gmix ε) xBar‖ ≤ (12 / 13) * |ε| := by
  rw [G_eq_tailDiag_of_rawF_head_eq_zero rowBound head μmix tail_bdd Mh fmix (gmix ε)
    det_unit (law_xBar ε) (Rbar_head ε), Pi.tailDiag]
  refine Pi.norm_diagCLM_apply_le _ _ norm_tailSymbol_le (fun i j => ?_) (Rbar ε)
    (fun i => ?_) (by positivity)
  · fin_cases i <;> fin_cases j <;> norm_num [tailBound]
  · rw [Fin.sum_univ_two]
    have h0 := norm_Rbar_zero ε
    have h1 : ‖Rbar ε 1‖ = 0 := by simp [Rbar]
    rw [h1]
    fin_cases i
    · norm_num [tailBound]
      nlinarith [abs_nonneg ε]
    · norm_num [tailBound]

/-- The coefficients of the exact polynomial derivative. -/
theorem coeff_Lc (v : V) (i : Fin 2) (n : ℤ) :
    coeff (Lc v i) n = -(1 / 4 : ℂ) * (coeff (v 0) n + coeff (v 1) n) := by
  change coeff ((-(1 / 4) : ℂ) • (v 0 + v 1)) n = _
  rw [coeff_smul, Pi.smul_apply, coeff_add, Pi.add_apply, smul_eq_mul]

/-- The finite head inverse is exact for the mixed Jacobian. -/
theorem head_exact : Mh ∘L Pi.headBlock head μmix Lc = Pi.headProj head := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply ext_coeff
  funext n
  simp only [ContinuousLinearMap.comp_apply, Mh, Pi.coeff_headDiag, Pi.headBlock,
    sub_apply, Pi.sub_apply, coeff_sub, Pi.headProj_apply, coeff_headProj,
    Fin.sum_univ_two, coeff_Lc]
  by_cases hn : n ∈ head
  · have he : n = 0 := Finset.mem_singleton.1 hn
    subst n
    simp only [hn, ite_true]
    fin_cases i <;> norm_num [headMatrix, μmix, σa, σb] <;> ring
  · simp [hn]

/-- The polynomial derivative at the centre is the point mass -1 / 4 in each variable. -/
theorem rawEval_pderiv (i k : Fin 2) :
    PolynomialFace.rawEval ((fmix i).pderiv k) cbar = Pi.single 0 (-(1 / 4)) := by
  fin_cases k <;>
    norm_num [fmix, q, CompPoly.pderiv, PolynomialFace.rawEval, cbar,
      RadiiPolynomial.DiscreteConvolution.single_addRingConvolution_single,
      ← Pi.single_add, ← Pi.single_neg]

/-- The generic physical Jacobian agrees with Lc. -/
theorem jac_eq : jacX rowBound fmix xBar = Lc.restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply ext_coeff
  funext n
  change coeff (jacX rowBound fmix xBar v i) n = coeff (Lc v i) n
  rw [coeff_jacX, Finset.sum_apply, Fin.sum_univ_two, coeff_xBar,
    rawEval_pderiv, rawEval_pderiv, coeff_Lc]
  rw [← addDelta, addDelta_addRingConvolution', addDelta_addRingConvolution']
  ring

/-- The interaction does not carry a tail mode onto the head. -/
theorem head_Lc_tail : Pi.headProj head ∘L Lc ∘L Pi.tailProj head = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply ext_coeff
  funext n
  by_cases hn : n ∈ head <;>
    simp [Pi.headProj_apply, coeff_headProj, coeff_Lc, Pi.tailProj_apply, coeff_tailProj, hn]

/-- The signed scalar coefficient of the tail derivative after cancellation. -/
def derivativeSymbol (i : Fin 2) (n : ℤ) : ℂ :=
  if n = 0 then 0 else if i = 0 then -(σa n)⁻¹ / 4 else (σb n)⁻¹ / 4

/-- Both species' tail derivative symbols are at most 3 / 13. -/
theorem norm_derivativeSymbol_le (i : Fin 2) (n : ℤ) : ‖derivativeSymbol i n‖ ≤ (3 / 13 : ℝ) := by
  by_cases hn : n = 0
  · simp [derivativeSymbol, hn]; norm_num
  · have ha := norm_inv_σa hn
    have hb := norm_inv_σb hn
    rw [norm_inv] at ha hb
    fin_cases i <;> norm_num [derivativeSymbol, hn, norm_div] <;> linarith

/-- Boundedness data for the cancelled tail derivative. -/
theorem derivativeSymbol_bdd (i : Fin 2) :
    BddAbove (Set.range fun n => ‖derivativeSymbol i n‖) :=
  ⟨3 / 13, Set.forall_mem_range.2 fun n => norm_derivativeSymbol_le i n⟩

/-- Tail composition exposes the cancellation between the mixed rows. -/
theorem tail_Lc_apply (v : V) (i : Fin 2) :
    (Pi.tailDiag (head : Set ℤ) μmix tail_bdd) (Lc v) i =
      diagCLM (E := E) (p := 1) (derivativeSymbol i) (derivativeSymbol_bdd i) (v 0 + v 1) := by
  apply ext_coeff
  funext n
  rw [Pi.coeff_tailDiag, coeff_diagCLM, coeff_add, Pi.add_apply]
  simp only [Fin.sum_univ_two, coeff_Lc, tailSymbol_eq]
  by_cases hn : n = 0
  · simp [hn, derivativeSymbol]
  · fin_cases i <;> simp [hn, derivativeSymbol] <;> ring

/-- The tail derivative defect is bounded by 6 / 13 in the physical maximum norm. -/
theorem norm_Z1_le :
    ‖PolynomialSystem.DG rowBound head μmix tail_bdd Mh fmix xBar -
      (Pi.blockMap head μmix Lc Mh).restrictScalars ℝ‖ ≤ 6 / 13 := by
  rw [DG_sub_blockMap_of_jacX_eq rowBound head μmix tail_bdd Mh fmix xBar Lc jac_eq,
    head_Lc_tail, ContinuousLinearMap.comp_zero, add_zero, norm_neg,
    ContinuousLinearMap.norm_restrictScalars]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [ContinuousLinearMap.comp_apply, tail_Lc_apply]
  calc
    _ ≤ ‖diagCLM (E := E) (p := 1) (derivativeSymbol i) (derivativeSymbol_bdd i)‖ * ‖v 0 + v 1‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (3 / 13) * (‖v 0‖ + ‖v 1‖) := mul_le_mul
      (norm_diagCLM_le (E := E) (p := 1) _ _ (norm_derivativeSymbol_le i) (by norm_num))
      (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ (3 / 13) * (‖v‖ + ‖v‖) := by
      gcongr <;> exact norm_le_pi_norm v _
    _ = (6 / 13) * ‖v‖ := by ring

end FourierGrayScott.Certificate
