import RadiiPolynomial.Applications.Fourier.SystemTransfer
import RadiiPolynomial.Applications.Fourier.SystemReality

/-!
# A small forced FitzHugh–Nagumo traveling-wave profile

The underlying unforced PDE is the FitzHugh–Nagumo system in Carter, de Rijk and Sandstede,
“Stability of traveling pulses with oscillatory tails in the FitzHugh–Nagumo system”, author
manuscript 29 March 2016, equation (1.1), p. 1:
https://www.math.kit.edu/iana2/~rijk/media/cdrs_stabfhn.pdf

Here the coordinate is z=x+t, the recovery/relaxation parameter and recovery coefficient are
one, and the threshold is 1/2. We add a signed profile forcing ε cos(z). Thus ε below denotes
forcing amplitude, not the recovery parameter of that source. The certified periodic profiles
satisfy u″-u′+u(u-1/2)(1-u)-w+ε cos(z)=0 and w′=u-w. No pulse or stability claim is made.

For |ε|≤1/512, one SYS certificate gives a unique original Fourier coefficient zero in the
maximum of two unit-weight complex ℓ¹ balls of radius 1/32 about zero. Reality and the generic
masked-order transfer give real periodic profiles, with two derivatives for u and one for w.
-/

open scoped ENNReal NNReal DiscreteConvolution Matrix
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier
noncomputable section
namespace FourierFitzHughNagumo

/-- The constant Fourier weight for the unweighted species space. -/
def unitW (_ : ℤ) : ℝ := 1
/-- The unit weight is strictly positive. -/
instance : PosWeight unitW := ⟨fun _ => zero_lt_one⟩
/-- Complex scalar fibres with the unit weight. -/
abbrev E := WeightedScalar ℂ unitW
/-- The full bilateral complex ℓ¹ species space. -/
abbrev X := WeightedLp ℤ E 1
/-- Two species with the maximum of their ℓ¹ norms. -/
abbrev V := Fin 2 → X
/-- The chosen carrier exponent is finite. -/
local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
/-- The derived frame weight is one at every frequency. -/
@[simp] theorem weight_one (n : ℤ) : FiberTrivialization.weight (E := E) n = 1 := by
  rw [WeightedScalar.fiberTrivialization_weight]; rfl

/-- The unit weight supplies the product bound with constant one. -/
theorem rowBound : RowBound (FiberTrivialization.weight (E := E)) ∞ 1 :=
  RowBound.top_of_eq_one weight_one

/-- The first-order recovery symbol. -/
def z (n : ℤ) : ℂ := 1 + Complex.I * n
/-- The second-order activator symbol, including drift and linear reaction. -/
def a (n : ℤ) : ℂ := -(n : ℂ)^2 - Complex.I * n - 1/2
/-- The activator Schur complement of the coupled symbol. -/
def schur (n : ℤ) : ℂ := a n - (z n)⁻¹
/-- The inverse recovery symbol. -/
def d (n : ℤ) : ℂ := (z n)⁻¹
/-- The inverse Schur complement. -/
def m (n : ℤ) : ℂ := (schur n)⁻¹
/-- The original coupled profile symbol in the exp(i*n*t) convention. -/
def μ (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := !![a n,-1;-1,z n]
/-- The full coupled modal inverse, written through its Schur complement. -/
def invSym (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![m n,m n*d n; m n*d n,d n + m n*(d n)^2]

/-- The recovery symbol has real part one. -/
lemma z_re (n : ℤ) : (z n).re = 1 := by simp [z]
/-- The recovery symbol is nonzero at every mode. -/
lemma z_ne (n : ℤ) : z n ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [z] at this
/-- The inverse recovery symbol has nonnegative real part. -/
lemma inv_z_re_nonneg (n : ℤ) : 0 ≤ ((z n)⁻¹).re := by
  rw [Complex.inv_re, z_re]
  exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
/-- The Schur complement has real part at most -1/2. -/
lemma schur_re (n : ℤ) : (schur n).re ≤ -(1/2 : ℝ) := by
  have h := inv_z_re_nonneg n
  have ha : (a n).re = -(n : ℝ)^2 - 1/2 := by simp [a, pow_two, Complex.mul_re]
  rw [schur, Complex.sub_re, ha]
  nlinarith

/-- The Schur complement never vanishes. -/
lemma schur_ne (n : ℤ) : schur n ≠ 0 := by
  intro h
  have := schur_re n
  rw [h] at this
  norm_num at this
/-- The inverse recovery symbol has modulus at most one. -/
lemma norm_d_le (n : ℤ) : ‖d n‖ ≤ 1 := by
  have h : 1 ≤ ‖z n‖ := by simpa [z_re] using Complex.abs_re_le_norm (z n)
  rw [d, norm_inv]
  exact (inv_le_one₀ (norm_pos_iff.mpr (z_ne n))).mpr h
/-- The inverse Schur complement has modulus at most two. -/
lemma norm_m_le (n : ℤ) : ‖m n‖ ≤ 2 := by
  have h : (1/2 : ℝ) ≤ ‖schur n‖ := by
    have hn := Complex.abs_re_le_norm (schur n)
    have hs := schur_re n
    rw [abs_of_neg (by linarith : (schur n).re < 0)] at hn
    linarith
  rw [m, norm_inv]
  calc
    _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 2 := by norm_num

/-- The explicit Schur matrix is the inverse of the original coupled symbol. -/
lemma μ_inv (n : ℤ) : (μ n)⁻¹ = invSym n := by
  have hm : m n * (a n - d n) = 1 := inv_mul_cancel₀ (schur_ne n)
  have hz : z n * d n = 1 := mul_inv_cancel₀ (z_ne n)
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, μ, invSym]
  · linear_combination hm
  · linear_combination d n * hm
  · linear_combination m n * hz
  · linear_combination (1 + m n * d n) * hz

/-- The original symbol is invertible at every frequency. -/
lemma det_unit (n : ℤ) : IsUnit (μ n).det := by
  have he : (μ n).det = schur n * z n := by
    simp [μ, Matrix.det_fin_two, schur]
    field_simp [z_ne]
  rw [he]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (schur_ne n) (z_ne n))

/-- Uniform entry caps whose largest row sum is five. -/
def cap : Fin 2 → Fin 2 → ℝ := !![2,2;2,3]
/-- The explicit modal inverse satisfies the stored entry bounds. -/
lemma invSym_bound (n : ℤ) (i j : Fin 2) : ‖invSym n i j‖ ≤ cap i j := by
  have hm := norm_m_le n
  have hd := norm_d_le n
  fin_cases i <;> fin_cases j
  · exact hm
  · simpa [invSym, cap, norm_mul] using mul_le_mul hm hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  · simpa [invSym, cap, norm_mul] using mul_le_mul hm hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  · change ‖d n + m n * (d n)^2‖ ≤ 3
    calc
      _ ≤ ‖d n‖ + ‖m n * (d n)^2‖ := norm_add_le _ _
      _ = ‖d n‖ + ‖m n‖ * ‖d n‖^2 := by rw [norm_mul, norm_pow]
      _ ≤ 1 + 2 * (1 : ℝ)^2 := by gcongr
      _ = 3 := by norm_num

/-- The empty-head tail inverse satisfies those same entry bounds. -/
lemma tail_bound (n : ℤ) (i j : Fin 2) :
    ‖Pi.tailSymbol (∅ : Set ℤ) μ n i j‖ ≤ cap i j := by
  simpa [Pi.tailSymbol, μ_inv] using invSym_bound n i j
/-- The matrix tail symbol has bounded entries. -/
lemma tail_bdd (i j : Fin 2) :
    BddAbove (Set.range fun n => ‖Pi.tailSymbol ((∅ : Finset ℤ) : Set ℤ) μ n i j‖) :=
  ⟨cap i j, Set.forall_mem_range.mpr fun n => by simpa using tail_bound n i j⟩

open PolynomialSystem
/-- The certificate uses no finite head. -/
abbrev head : Finset ℤ := ∅
/-- The head operator is zero because the head is empty. -/
abbrev Mh : V →L[ℂ] V := 0
/-- The polynomial Jacobian at the zero centre is zero. -/
abbrev Lc : V →L[ℂ] V := 0
/-- The public system preconditioner is the full modal inverse. -/
abbrev A : V →L[ℂ] V := PolynomialSystem.AX head μ tail_bdd Mh

/-- The polynomial subtracted by SYS is u³-(3/2)u². -/
def rate : CompPoly 2 :=
  .sub (.mul (.mul (.X 0) (.X 0)) (.X 0)) (.smul (3/2) (.mul (.X 0) (.X 0)))
/-- Only the activator equation carries the cubic polynomial rate. -/
def f : Fin 2 → CompPoly 2 := ![rate, .C 0]
/-- SYS subtracts the negative signed cosine forcing in the activator equation. -/
def g (ε : ℝ) : V := ![-cosineForcing ε, 0]
/-- The original unsummed profile residual, without equation-row mixing. -/
abbrev raw (ε : ℝ) := PolynomialSystem.rawF μ f (g ε)
/-- The public preconditioned system map. -/
abbrev G (ε : ℝ) := PolynomialSystem.G rowBound head μ tail_bdd Mh f (g ε)

/-- The projection onto the empty head is zero. -/
lemma P_zero : Pi.headProj (𝕜 := ℂ) (E := E) (p := 1) (ι := Fin 2) head = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply ext_coeff
  funext n
  simp [Pi.headProj_apply, coeff_headProj, head]
/-- The full preconditioner has norm at most five. -/
lemma norm_A_le : ‖A‖ ≤ 5 := by
  change ‖PolynomialSystem.AX head μ tail_bdd Mh‖ ≤ _
  simp only [PolynomialSystem.AX, ContinuousLinearMap.zero_comp, zero_add]
  exact Pi.norm_diagCLM_le _ tail_bdd (fun n i j => by simpa using tail_bound n i j)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [cap])
    (fun i => by fin_cases i <;> norm_num [cap, Fin.sum_univ_two]) (by norm_num)
/-- The forcing tuple has norm at most the absolute amplitude. -/
lemma norm_g_le (ε : ℝ) : ‖g ε‖ ≤ |ε| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg ε)).2
  intro i
  fin_cases i
  · change ‖-(cosineForcing ε : X)‖ ≤ |ε|
    rw [norm_neg]
    exact norm_cosineForcing_le_unit (p := 1) ε
  · simp [g]

/-- Both polynomial equations vanish at the homogeneous zero centre. -/
lemma eval_zero : (fun i => (f i).evalBanach
    (0 : Fin 2 → ConvolutionAlgebra E 1 rowBound)) = 0 := by
  funext i
  fin_cases i <;> simp [f, rate, CompPoly.evalBanach]
/-- The physical polynomial term vanishes at zero. -/
lemma poly_zero : PolynomialSystem.polyTerm rowBound f (0 : V) = 0 := by
  simp only [PolynomialSystem.polyTerm, map_zero]
  rw [eval_zero, map_zero]
/-- The physical polynomial Jacobian vanishes at zero. -/
lemma jac_zero : PolynomialFace.jacX rowBound f (0 : V) = 0 := by
  have hj : CompPoly.jacCLM f (0 : Fin 2 → ConvolutionAlgebra E 1 rowBound) = 0 := by
    ext h i
    rw [CompPoly.jacCLM_apply]
    fin_cases i <;> simp [f, rate, CompPoly.jacobian, CompPoly.pderiv, CompPoly.evalBanach]
  simp [PolynomialFace.jacX, hj]
/-- At zero the preconditioned residual is minus the preconditioned forcing. -/
lemma G_zero (ε : ℝ) : G ε 0 = -(A (g ε)) := by
  change PolynomialSystem.G rowBound head μ tail_bdd Mh f (g ε) (0 : V) = _
  rw [PolynomialSystem.G_apply, poly_zero]
  simp [A, PolynomialSystem.AX]
/-- The residual bound is five times the absolute signed amplitude. -/
lemma norm_G_le (ε : ℝ) : ‖G ε 0‖ ≤ 5 * |ε| := by
  rw [G_zero, norm_neg]
  exact (A.le_opNorm _).trans (mul_le_mul norm_A_le (norm_g_le ε) (norm_nonneg _) (by norm_num))
/-- The exact inverse and zero Jacobian give zero linear defect. -/
lemma norm_Z1 : ‖PolynomialSystem.DG rowBound head μ tail_bdd Mh f (0 : V) -
    (Pi.blockMap head μ Lc Mh).restrictScalars ℝ‖ ≤ 0 := by
  have h := PolynomialSystem.DG_sub_blockMap_of_jacX_eq rowBound head μ tail_bdd Mh f (0 : V) Lc
    (by simpa using jac_zero)
  simp [h]

/-- The cubic directional recursion is bounded by 3r+3r² at r=1/32. -/
lemma polynomial_variation (i : Fin 2) :
    (f i).lipschitzBoundK 1 (FiberTrivialization.weight (E := E) 0)
      ((0 : Fin 2 → ℝ) + fun _ => 1/32) -
    (f i).lipschitzBoundK 1 (FiberTrivialization.weight (E := E) 0) (0 : Fin 2 → ℝ) ≤ 99/1024 := by
  fin_cases i <;> norm_num [f, rate, CompPoly.lipschitzBoundK, CompPoly.normBoundK]

/-- The radii polynomial is strictly negative throughout the signed amplitude range. -/
lemma radii_negative (ε : ℝ) (he : |ε| ≤ 1/512) :
    generalRadiiPolynomial (5*|ε|) 0 0 (fun _ => 16) (1/32) < 0 := by
  norm_num [generalRadiiPolynomial]
  linarith

/-- One public SYS certificate gives a unique original coefficient zero in the maximum ℓ¹ ball. -/
theorem existsUnique_original (ε : ℝ) (he : |ε| ≤ 1/512) :
    ∃! a ∈ closedBall (0 : V) (1/32), raw ε a = 0 := by
  apply PolynomialSystem.existsUnique_rawF rowBound head μ tail_bdd Mh f (g ε) Lc
    (by simp) (fun n _ => det_unit n) (Y₀ := 5*|ε|) (Z₀ := 0) (Z₁ := 0) (Z₂ := 16)
    (Λb := 5) (N := 99/1024) (β := 0) (δ := fun _ => 1/32) (by norm_num)
  · exact norm_G_le ε
  · simp [P_zero]
  · exact norm_Z1
  · exact polynomial_variation
  · intro i; simp
  · intro i; exact le_rfl
  · exact norm_A_le
  · norm_num
  · exact radii_negative ε he

/-- The real profile coefficients make the original symbol conjugate symmetric. -/
lemma symbol_conj (n : ℤ) (i j : Fin 2) :
    μ (-n) i j = starRingEnd ℂ (μ n i j) := by
  fin_cases i <;> fin_cases j <;> simp [μ, a, z, map_ofNat]
/-- The shared signed cosine has conjugate-symmetric forcing coefficients. -/
lemma forcing_conj (ε : ℝ) (i : Fin 2) (n : ℤ) :
    coeff (g ε i) (-n) = starRingEnd ℂ (coeff (g ε i) n) := by
  fin_cases i
  · change coeff (-(cosineForcing ε : X)) (-n) = starRingEnd ℂ (coeff (-(cosineForcing ε : X)) n)
    simp only [coeff_neg, Pi.neg_apply, map_neg, coeff_cosineForcing_conj]
  · simp [g]
/-- Complex coefficient uniqueness in the invariant ball forces conjugate symmetry. -/
lemma coefficients_symmetric (ε : ℝ) (a : V) (ha : a ∈ closedBall (0 : V) (1/32))
    (hz : raw ε a = 0) (hu : ∀ b ∈ closedBall (0 : V) (1/32), raw ε b = 0 → b = a) :
    ∀ j n, coeff (a j) (-n) = starRingEnd ℂ (coeff (a j) n) :=
  PolynomialSystem.conjSymmetric_of_unique_rawF (fun _ => rfl) μ f (g ε) 0 a (1/32)
    symbol_conj (forcing_conj ε) (by intros; simp) hu ha hz
/-- Unit-weight ℓ¹ membership gives absolute coefficient summability. -/
lemma summable_coeff (x : X) : Summable fun n => ‖coeff x n‖ :=
  summable_norm_coeff_one (c := 1) (by norm_num) (fun n => by rw [weight_one]) x

/-- The real zeroth-order coupling matrix. -/
def c0 : Matrix (Fin 2) (Fin 2) ℝ := !![-1/2,-1;-1,1]
/-- The real first-order drift and recovery matrix. -/
def c1 : Matrix (Fin 2) (Fin 2) ℝ := !![-1,0;0,1]
/-- Only the activator carries a second derivative. -/
def c2 : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
/-- The Boolean principal-order mask selects only the activator. -/
def second : Fin 2 → Bool := ![true,false]
/-- The original symbol is exactly the real matrix differential symbol. -/
lemma symbol_eq : μ = SystemTransfer.symbol2 (c0.map Complex.ofReal)
    (c1.map Complex.ofReal) (c2.map Complex.ofReal) := by
  funext n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [μ, a, z, c0, c1, c2, SystemTransfer.symbol2_apply] <;> ring
/-- Unselected second-order columns vanish. -/
lemma off_mask_zero (i j : Fin 2) (hj : second j = false) : c2 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [second, c2]
/-- The selected first/second-order principal columns form the identity matrix. -/
lemma principal_id : SystemTransfer.principal second c1 c2 =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [SystemTransfer.principal, second, c2, c1]

/-- The original, unsummed Fourier coefficient equations of the two profiles. -/
def originalEquations (ε : ℝ) (v : V) : Prop := ∀ n : ℤ,
    (-(n : ℂ)^2 - Complex.I*n - 1/2) * coeff (v 0) n - coeff (v 1) n -
      ((coeff (v 0) ⋆ᵣ₊ coeff (v 0)) ⋆ᵣ₊ coeff (v 0)) n +
      (3/2 : ℂ) * (coeff (v 0) ⋆ᵣ₊ coeff (v 0)) n + (ε : ℂ) * cosCoeff n = 0 ∧
    -coeff (v 0) n + (1 + Complex.I*n) * coeff (v 1) n = 0
/-- The raw residual components have exactly the original nonlinear coefficient expressions. -/
lemma raw_components (ε : ℝ) (v : V) (n : ℤ) :
    raw ε v 0 n = (-(n : ℂ)^2 - Complex.I*n - 1/2) * coeff (v 0) n - coeff (v 1) n -
      ((coeff (v 0) ⋆ᵣ₊ coeff (v 0)) ⋆ᵣ₊ coeff (v 0)) n +
      (3/2 : ℂ) * (coeff (v 0) ⋆ᵣ₊ coeff (v 0)) n + (ε : ℂ) * cosCoeff n ∧
    raw ε v 1 n = -coeff (v 0) n + (1 + Complex.I*n) * coeff (v 1) n := by
  constructor
  · simp [raw, PolynomialSystem.rawF, μ, a, f, rate, g, Fin.sum_univ_two,
      PolynomialFace.rawEval, coeff_cosineForcing]
    ring
  · simp [raw, PolynomialSystem.rawF, μ, z, f, g, Fin.sum_univ_two, PolynomialFace.rawEval]
/-- The literal original coefficient equations are exactly the raw zero equation. -/
lemma originalEquations_iff (ε : ℝ) (v : V) : originalEquations ε v ↔ raw ε v = 0 := by
  constructor
  · intro h
    funext i n
    obtain ⟨e0,e1⟩ := raw_components ε v n
    fin_cases i
    · exact e0.trans (h n).1
    · exact e1.trans (h n).2
  · intro h n
    obtain ⟨e0,e1⟩ := raw_components ε v n
    exact ⟨e0.symm.trans (congrFun (congrFun h 0) n), e1.symm.trans (congrFun (congrFun h 1) n)⟩

/-- The activator forcing realizes the negative signed cosine required by SYS subtraction. -/
lemma real_forcing_zero (ε t : ℝ) : realRealization (coeff (g ε 0)) t = -ε * Real.cos t := by
  change (realization (coeff (-(cosineForcing ε : X))) t).re = _
  rw [coeff_neg, realization_neg, realization_cosineForcing]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring
/-- The recovery equation has zero forcing. -/
lemma real_forcing_one (ε t : ℝ) : realRealization (coeff (g ε 1)) t = 0 := by
  simp [g, realRealization, realization]
/-- The real Fourier profile of a certified species. -/
def profile (v : V) (j : Fin 2) : ℝ → ℝ := realRealization (coeff (v j))

/-- The unique original coefficient zero is conjugate symmetric. -/
theorem exists_original_symmetric (ε : ℝ) (he : |ε| ≤ 1/512) :
    ∃ v ∈ closedBall (0 : V) (1/32), raw ε v = 0 ∧
      (∀ b ∈ closedBall (0 : V) (1/32), raw ε b = 0 → b = v) ∧
      (∀ j n, coeff (v j) (-n) = starRingEnd ℂ (coeff (v j) n)) := by
  obtain ⟨v, ⟨hv,hz⟩, hu⟩ := existsUnique_original ε he
  have hu' : ∀ b ∈ closedBall (0 : V) (1/32), raw ε b = 0 → b = v :=
    fun b hb hbz => hu b ⟨hb,hbz⟩
  exact ⟨v,hv,hz,hu',coefficients_symmetric ε v hv hz hu'⟩

/-- For real `ε` with `|ε| ≤ 1/512`, there is a coefficient pair `v` with `‖v‖ ≤ 1/32`
in the maximum of the two unit-weight complex `ℓ¹` norms. Its real, `2π`-periodic profiles
`u = profile v 0` and `w = profile v 1` satisfy
`u'' - u' + u (u - 1/2) (1 - u) - w + ε cos t = 0` and `w' = u - w` at every real `t`.
Both profiles are differentiable and `u` has a differentiable first derivative. The pair is
unique among coefficient pairs in that ball satisfying `originalEquations`; no uniqueness
of functions is claimed. -/
theorem exists_periodic_solution (ε : ℝ) (he : |ε| ≤ 1/512) :
    ∃ v ∈ closedBall (0 : V) (1/32), originalEquations ε v ∧
      (∀ b ∈ closedBall (0 : V) (1/32), originalEquations ε b → b = v) ∧
      (∀ j (t : ℝ), HasSum (fun n : ℤ => coeff (v j) n * Complex.exp (n * t * Complex.I))
        ((profile v j t : ℝ) : ℂ)) ∧
      (∀ j, Function.Periodic (profile v j) (2 * Real.pi)) ∧
      (∀ j, Differentiable ℝ (profile v j)) ∧
      Differentiable ℝ (deriv (profile v 0)) ∧
      ∀ t : ℝ,
        deriv (deriv (profile v 0)) t - deriv (profile v 0) t +
          profile v 0 t * (profile v 0 t - 1/2) * (1 - profile v 0 t) -
          profile v 1 t + ε * Real.cos t = 0 ∧
        deriv (profile v 1) t = profile v 0 t - profile v 1 t := by
  obtain ⟨v,hv,hz,hu,hsym⟩ := exists_original_symmetric ε he
  have hs : ∀ j, Summable fun n => ‖coeff (v j) n‖ := fun j => summable_coeff (v j)
  have hg : ∀ j, Summable fun n => ‖coeff (g ε j) n‖ := fun j => summable_coeff (g ε j)
  have hD : IsUnit (SystemTransfer.principal second c1 c2).det := by
    rw [principal_id]
    simp
  have hE : PolynomialSystem.rawF (SystemTransfer.symbol2 (c0.map Complex.ofReal)
      (c1.map Complex.ofReal) (c2.map Complex.ofReal)) f (g ε) v = 0 := by
    rw [← symbol_eq]
    exact hz
  obtain ⟨hp,hfirst,hsecond,hEq⟩ := SystemTransfer.system_transfer_mixed_real second c0 c1 c2
    off_mask_zero hD f hs hg hsym (fun j n => congrFun (congrFun hE j) n)
  refine ⟨v,hv,(originalEquations_iff ε v).2 hz,
    (fun b hb hbz => hu b hb ((originalEquations_iff ε b).1 hbz)),
    ?_,hp,hfirst,hsecond 0 (by rfl),fun t => ⟨?_,?_⟩⟩
  · intro j t
    rw [profile, ofReal_realRealization (hsym j) t]
    exact hasSum_realization (hs j) t
  · have e := hEq 0 t
    simp [Fin.sum_univ_two, c0, c1, c2, f, rate, CompPoly.evalBanach, real_forcing_zero] at e
    simp only [profile]
    linear_combination e
  · have e := hEq 1 t
    simp [Fin.sum_univ_two, c0, c1, c2, f, CompPoly.evalBanach, real_forcing_one] at e
    simp only [profile]
    linear_combination e

end FourierFitzHughNagumo
