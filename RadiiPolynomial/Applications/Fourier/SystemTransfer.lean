import RadiiPolynomial.Applications.Fourier.PolynomialSystem
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-!
# Fourier realization of polynomial systems with component-dependent order

For raw absolutely summable coefficient families solving
`μ(n) a_n − f(a)_n − g_n = 0`, with `μ(n) = c₀ + i n c₁ − n² c₂`, a Boolean mask
selects the second-order components. The second-order columns vanish off the mask, and the
matrix of selected principal columns (c₂ on the mask, c₁ off it) has unit determinant.
Under these hypotheses the realizations are `2π`-periodic, differentiable in every component,
and twice differentiable on the mask, and satisfy the matrix differential equation.
Real matrices and conjugate-symmetric unknown coefficients give the corresponding real
statement; the forcing needs only absolute summability.

The uniform second-order moment bootstrap is the analytic engine: projection onto the masked
family gives a uniform second-order equation with identity leading matrix. The uniform
first- and second-order transfer statements are corollaries of the mixed-order theorem.
-/

open scoped ComplexConjugate DiscreteConvolution
open RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open Complex (I)

noncomputable section

namespace RadiiPolynomial.Fourier.SystemTransfer

/-- The sum of two absolutely summable families has summable norms. -/
private theorem summable_norm_add {f g : ℤ → ℂ} (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) : Summable fun n => ‖(f + g) n‖ :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_add_le _ _

/-- The difference of two absolutely summable families has summable norms. -/
private theorem summable_norm_sub {f g : ℤ → ℂ} (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) : Summable fun n => ‖(f - g) n‖ :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_sub_le _ _

/-! ### The realization of a raw convolution polynomial -/

/-- **The realization of a raw convolution polynomial is the polynomial of the realizations**:
for absolutely summable `c : Fin L → ℤ → ℂ` and every syntax `P`, `rawEval P c` is absolutely
summable and `u_{P(c)}(t) = P(u_{c₁}(t), …, u_{c_L}(t))` (`evalBanach` in `ℂ`). -/
theorem rawEval_realization {L : ℕ} (P : CompPoly L) {c : Fin L → ℤ → ℂ}
    (hc : ∀ i, Summable fun n => ‖c i n‖) :
    (Summable fun n => ‖PolynomialFace.rawEval P c n‖) ∧
      ∀ t, realization (PolynomialFace.rawEval P c) t =
        P.evalBanach (fun i => realization (c i) t) := by
  induction P with
  | C r =>
    refine ⟨summable_norm_single 0 _, fun t => ?_⟩
    change realization (Pi.single 0 (algebraMap ℝ ℂ ((r : ℚ) : ℝ))) t =
      algebraMap ℝ ℂ ((r : ℚ) : ℝ)
    rw [realization_single, Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]
  | X i => exact ⟨hc i, fun t => rfl⟩
  | add P Q hP hQ =>
    refine ⟨summable_norm_add hP.1 hQ.1, fun t => ?_⟩
    change realization (PolynomialFace.rawEval P c + PolynomialFace.rawEval Q c) t =
      P.evalBanach _ + Q.evalBanach _
    rw [realization_add hP.1 hQ.1, hP.2, hQ.2]
  | sub P Q hP hQ =>
    refine ⟨summable_norm_sub hP.1 hQ.1, fun t => ?_⟩
    change realization (PolynomialFace.rawEval P c - PolynomialFace.rawEval Q c) t =
      P.evalBanach _ - Q.evalBanach _
    rw [realization_sub hP.1 hQ.1, hP.2, hQ.2]
  | mul P Q hP hQ =>
    refine ⟨DiscreteConvolution.summable_norm_addRingConvolution hP.1 hQ.1, fun t => ?_⟩
    change realization (PolynomialFace.rawEval P c ⋆ᵣ₊ PolynomialFace.rawEval Q c) t =
      P.evalBanach _ * Q.evalBanach _
    rw [realization_addRingConvolution hP.1 hQ.1, hP.2, hQ.2]
  | neg P hP =>
    refine ⟨hP.1.congr fun n => (norm_neg (PolynomialFace.rawEval P c n)).symm, fun t => ?_⟩
    change realization (-PolynomialFace.rawEval P c) t = -(P.evalBanach _)
    rw [realization_neg, hP.2]
  | smul r P hP =>
    refine ⟨(hP.1.mul_left ‖algebraMap ℝ ℂ ((r : ℚ) : ℝ)‖).congr fun n =>
      (norm_smul (algebraMap ℝ ℂ ((r : ℚ) : ℝ)) (PolynomialFace.rawEval P c n)).symm, fun t => ?_⟩
    change realization (algebraMap ℝ ℂ ((r : ℚ) : ℝ) • PolynomialFace.rawEval P c) t =
      ((r : ℚ) : ℝ) • P.evalBanach _
    rw [realization_smul, hP.2, Algebra.smul_def]

/-! ### The symbol and the uniform second-order bootstrap -/

/-- **The second-order symbol** `μ(n) = c₀ + (n i) c₁ − n² c₂`. -/
def symbol2 {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ) (n : ℤ) : Matrix (Fin L) (Fin L) ℂ :=
  c₀ + ((n : ℂ) * I) • c₁ - ((n : ℂ) ^ 2) • c₂

/-- The entry of the symbol is `c₀ + i n c₁ − n² c₂`. -/
theorem symbol2_apply {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ) (n : ℤ) (l j : Fin L) :
    symbol2 c₀ c₁ c₂ n l j = c₀ l j + n * I * c₁ l j - (n : ℂ) ^ 2 * c₂ l j := by
  simp only [symbol2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- A left inverse bounds a vector by its image: `D c = 1 ⇒ ‖v_k‖ ≤ ∑_l ‖D_{kl}‖ ‖(c v)_l‖`. -/
private theorem norm_le_of_mul_eq_one {L : ℕ} {D c : Matrix (Fin L) (Fin L) ℂ} (hD : D * c = 1)
    (v : Fin L → ℂ) (k : Fin L) : ‖v k‖ ≤ ∑ l, ‖D k l‖ * ‖∑ j, c l j * v j‖ := by
  have h := congrFun (Matrix.mulVec_mulVec v D c) k
  rw [hD, Matrix.one_mulVec] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct]
  exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => norm_mul _ _))

/-- **The bootstrap** (i): if `det c₂` is a unit, `a` and `g` are absolutely summable and the
coefficient equations hold at every mode, then `n² aₙ` is absolutely summable. The tail of the
equation gives `n² c₂ aₙ = c₀ aₙ + i n c₁ aₙ − (f(a)ₙ + gₙ)`; the first-order term is absorbed for
`|n| ≥ 2 (L B)²`. This uniform estimate is also the analytic engine of
`summable_moments`, applied there to the projected second-order family. -/
theorem summable_moment2 {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ) (hc₂ : IsUnit c₂.det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) (k : Fin L) :
    Summable fun n => ‖derivCoeff (derivCoeff (a k)) n‖ := by
  have hD : c₂⁻¹ * c₂ = 1 := Matrix.nonsing_inv_mul c₂ hc₂
  obtain ⟨r, hr_def⟩ : ∃ r : Fin L → ℤ → ℂ, ∀ l n, r l n = PolynomialFace.rawEval (f l) a n + g l n :=
    ⟨_, fun _ _ => rfl⟩
  have hr : ∀ l, Summable fun n => ‖r l n‖ := fun l =>
    ((rawEval_realization (f l) ha).1.add (hg l)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => by rw [hr_def]; exact norm_add_le _ _
  obtain ⟨B₀, hB₀⟩ := Finite.exists_le
    (fun p : Fin L × Fin L => ‖c₂⁻¹ p.1 p.2‖ + ‖c₀ p.1 p.2‖ + ‖c₁ p.1 p.2‖)
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = max B₀ 0 := ⟨_, rfl⟩
  have hB : 0 ≤ B := hB_def ▸ le_max_right _ _
  have hBle : B₀ ≤ B := hB_def ▸ le_max_left _ _
  have hBD : ∀ k l, ‖c₂⁻¹ k l‖ ≤ B := fun k l => by
    have := hB₀ (k, l)
    linarith [norm_nonneg (c₀ k l), norm_nonneg (c₁ k l)]
  have hB0 : ∀ k l, ‖c₀ k l‖ ≤ B := fun k l => by
    have := hB₀ (k, l)
    linarith [norm_nonneg (c₂⁻¹ k l), norm_nonneg (c₁ k l)]
  have hB1 : ∀ k l, ‖c₁ k l‖ ≤ B := fun k l => by
    have := hB₀ (k, l)
    linarith [norm_nonneg (c₂⁻¹ k l), norm_nonneg (c₀ k l)]
  obtain ⟨S, hS_def⟩ : ∃ S : ℤ → ℝ, ∀ n, S n = ∑ j, ‖a j n‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R : ℤ → ℝ, ∀ n, R n = ∑ l, ‖r l n‖ := ⟨_, fun _ => rfl⟩
  have hS : Summable S := (summable_sum fun j _ => ha j).congr fun n => (hS_def n).symm
  have hR : Summable R := (summable_sum fun l _ => hr l).congr fun n => (hR_def n).symm
  have hS0 : ∀ n, 0 ≤ S n := fun n => hS_def n ▸ Finset.sum_nonneg fun j _ => norm_nonneg _
  have hR0 : ∀ n, 0 ≤ R n := fun n => hR_def n ▸ Finset.sum_nonneg fun j _ => norm_nonneg _
  have hsumB : ∀ M : Matrix (Fin L) (Fin L) ℂ, (∀ l j, ‖M l j‖ ≤ B) →
      ∀ l n, ‖∑ j, M l j * a j n‖ ≤ B * S n := fun M hM l n =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM l j) (norm_nonneg _))).trans_eq
        (by rw [hS_def, Finset.mul_sum]))
  -- step A: the image under `c₂` of `n² a`
  have hA : ∀ l (n : ℤ), ‖∑ j, c₂ l j * ((n : ℂ) ^ 2 * a j n)‖ ≤
      B * S n + |(n : ℝ)| * (B * S n) + ‖r l n‖ := by
    intro l n
    have e : ∑ j, c₂ l j * ((n : ℂ) ^ 2 * a j n) =
        ∑ j, c₀ l j * a j n + (n * I) * ∑ j, c₁ l j * a j n - r l n := by
      have h := hE l n
      simp only [symbol2_apply] at h
      have e2 : ∑ j, (c₀ l j + n * I * c₁ l j - (n : ℂ) ^ 2 * c₂ l j) * a j n =
          ∑ j, c₀ l j * a j n + (n * I) * ∑ j, c₁ l j * a j n -
            ∑ j, c₂ l j * ((n : ℂ) ^ 2 * a j n) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hr_def]
      linear_combination e2 - h
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hsumB c₀ hB0 l n) ?_)) le_rfl)
    rw [norm_mul, show ‖(n : ℂ) * I‖ = |(n : ℝ)| by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]]
    exact mul_le_mul_of_nonneg_left (hsumB c₁ hB1 l n) (abs_nonneg _)
  -- step B: each component through the left inverse
  have hBk : ∀ k (n : ℤ), ‖(n : ℂ) ^ 2 * a k n‖ ≤
      B * (L * (B * S n + |(n : ℝ)| * (B * S n)) + R n) := by
    intro k n
    refine (norm_le_of_mul_eq_one hD (fun j => (n : ℂ) ^ 2 * a j n) k).trans ?_
    refine (Finset.sum_le_sum fun l _ => mul_le_mul (hBD k l) (hA l n) (norm_nonneg _) hB).trans_eq
      ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hR_def]
  -- step C: the sum over the components
  have hC : ∀ n : ℤ, (n : ℝ) ^ 2 * S n ≤ L * (B * (L * (B * S n + |(n : ℝ)| * (B * S n)) + R n)) := by
    intro n
    rw [show (n : ℝ) ^ 2 * S n = ∑ k, (n : ℝ) ^ 2 * ‖a k n‖ by rw [hS_def, Finset.mul_sum]]
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have := hBk k n
    rwa [norm_mul, norm_pow, Complex.norm_intCast, sq_abs] at this
  -- step D: absorption of the first-order term
  have key : ∀ n : ℤ, 2 * (L * B) ^ 2 ≤ |(n : ℝ)| →
      (n : ℝ) ^ 2 * S n ≤ 2 * (L * B) ^ 2 * S n + 2 * (L * B) * R n := by
    intro n hn
    have hc := hC n
    have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
    have h1 : (L * B) ^ 2 * |(n : ℝ)| * S n ≤ (n : ℝ) ^ 2 * S n / 2 := by
      rw [hsq]
      nlinarith [mul_nonneg (sub_nonneg.2 hn) (mul_nonneg (abs_nonneg (n : ℝ)) (hS0 n))]
    nlinarith [hc, h1]
  have hfin : Set.Finite {n : ℤ | |(n : ℝ)| < 2 * (L * B) ^ 2} := by
    refine (Set.finite_Icc (-⌈2 * ((L : ℝ) * B) ^ 2⌉) ⌈2 * ((L : ℝ) * B) ^ 2⌉).subset fun n hn => ?_
    have hn' : |(n : ℝ)| < 2 * ((L : ℝ) * B) ^ 2 := hn
    have h := abs_lt.1 hn'
    have hc := Int.le_ceil (2 * ((L : ℝ) * B) ^ 2)
    constructor
    · have : ((-⌈2 * ((L : ℝ) * B) ^ 2⌉ : ℤ) : ℝ) < n := by push_cast; linarith [h.1]
      exact_mod_cast this.le
    · have : (n : ℝ) < (⌈2 * ((L : ℝ) * B) ^ 2⌉ : ℤ) := by linarith [h.2]
      exact_mod_cast this.le
  have hmom : Summable fun n : ℤ => (n : ℝ) ^ 2 * S n :=
    Summable.of_norm_bounded_eventually ((hS.mul_left _).add (hR.mul_left _))
      (Filter.eventually_cofinite.2 (hfin.subset fun n hn => by
        by_contra hlt
        exact hn (by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hS0 n))]
          exact key n (not_lt.1 hlt))))
  -- step E: the component `k`
  refine hmom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_derivCoeff, norm_derivCoeff, ← mul_assoc, ← sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hS_def n ▸ Finset.single_le_sum
    (fun j _ => norm_nonneg (a j n)) (Finset.mem_univ k)) (sq_nonneg _)

/-- Keep the second-order components and zero the others. -/
private def maskSeq {L : ℕ} (second : Fin L → Bool) (a : Fin L → ℤ → ℂ) : Fin L → ℤ → ℂ :=
  fun j n => if second j then a j n else 0

/-- A retained component is unchanged as a whole coefficient function. -/
private theorem maskSeq_true {L : ℕ} (second : Fin L → Bool) (a : Fin L → ℤ → ℂ)
    (j : Fin L) (hj : second j = true) : maskSeq second a j = a j := by
  funext n
  simp [maskSeq, hj]

/-- The principal matrix takes c₂ columns on the second-order mask and c₁ columns elsewhere. -/
def principal {R : Type*} {L : ℕ} (second : Fin L → Bool) (c₁ c₂ : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin L) (Fin L) R := fun i j => if second j then c₂ i j else c₁ i j

/-- Absolute summability is preserved by a finite constant matrix. -/
private theorem summable_matrix {L J : ℕ} (A : Matrix (Fin L) (Fin J) ℂ)
    {a : Fin J → ℤ → ℂ} (ha : ∀ j, Summable fun n => ‖a j n‖) (i : Fin L) :
    Summable fun n => ‖∑ j, A i j * a j n‖ := by
  have hs : Summable fun n => ∑ j, ‖A i j‖ * ‖a j n‖ :=
    summable_sum fun j _ => (ha j).mul_left ‖A i j‖
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])

/-- Masks preserve absolute summability. -/
private theorem summable_mask {L : ℕ} (second : Fin L → Bool) {a : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (j : Fin L) :
    Summable fun n => ‖maskSeq second a j n‖ := by
  cases h : second j <;> simp only [maskSeq, h, Bool.false_eq_true, ↓reduceIte, norm_zero]
  · exact summable_zero
  · exact ha j

/-- The highest available derivative coefficient in each component. -/
private def principalDeriv {L : ℕ} (second : Fin L → Bool) (a : Fin L → ℤ → ℂ)
    (j : Fin L) : ℤ → ℂ :=
  if second j then derivCoeff (derivCoeff (a j)) else derivCoeff (a j)

/-- The coefficient equation in derivative form, with the selected principal derivatives. -/
private theorem principal_equation {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n -
      PolynomialFace.rawEval (f l) a n - g l n = 0) (l : Fin L) (n : ℤ) :
    ∑ j, principal second c₁ c₂ l j * principalDeriv second a j n +
      ∑ j, c₁ l j * derivCoeff (maskSeq second a j) n =
        PolynomialFace.rawEval (f l) a n + g l n - ∑ j, c₀ l j * a j n := by
  have h := hE l n
  have he : ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n =
      ∑ j, c₀ l j * a j n +
        (∑ j, principal second c₁ c₂ l j * principalDeriv second a j n +
          ∑ j, c₁ l j * derivCoeff (maskSeq second a j) n) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [symbol2_apply]
    cases hj : second j
    · simp only [principal, principalDeriv, maskSeq, hj, Bool.false_eq_true, ↓reduceIte,
        hc₂ l j hj, mul_zero, sub_zero, derivCoeff]
      ring
    · simp only [principal, principalDeriv, maskSeq, hj, ↓reduceIte, derivCoeff]
      linear_combination -(c₂ l j * (n : ℂ)^2 * a j n) * Complex.I_sq
  linear_combination h - he

/-- Inverting the principal matrix expresses every selected derivative through the known
residual and the first derivative of the second-order mask. -/
private theorem principalDeriv_eq {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hD : IsUnit (principal second c₁ c₂).det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n -
      PolynomialFace.rawEval (f l) a n - g l n = 0) (k : Fin L) (n : ℤ) :
    principalDeriv second a k n =
      ∑ l, (principal second c₁ c₂)⁻¹ k l *
        (PolynomialFace.rawEval (f l) a n + g l n - ∑ j, c₀ l j * a j n) -
      ∑ j, ((principal second c₁ c₂)⁻¹ * c₁) k j * derivCoeff (maskSeq second a j) n := by
  have e := congrFun (Matrix.mulVec_mulVec (fun j => principalDeriv second a j n)
    (principal second c₁ c₂)⁻¹ (principal second c₁ c₂)) k
  rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec] at e
  change (∑ l, (principal second c₁ c₂)⁻¹ k l *
    (∑ j, principal second c₁ c₂ l j * principalDeriv second a j n)) = _ at e
  rw [← e]
  have hp (l : Fin L) : ∑ j, principal second c₁ c₂ l j * principalDeriv second a j n =
      (PolynomialFace.rawEval (f l) a n + g l n - ∑ j, c₀ l j * a j n) -
        ∑ j, c₁ l j * derivCoeff (maskSeq second a j) n := by
    linear_combination principal_equation second c₀ c₁ c₂ hc₂ f hE l n
  simp_rw [hp, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  simpa only [Matrix.mulVec, dotProduct] using congrFun
    (Matrix.mulVec_mulVec (fun j => derivCoeff (maskSeq second a j) n)
      (principal second c₁ c₂)⁻¹ c₁) k

/-- The differential symbol equals its zeroth, first and second derivative coefficient terms. -/
private theorem symbol_derivatives {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (a : Fin L → ℤ → ℂ) (l : Fin L) (n : ℤ) :
    ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n =
      ∑ j, (c₀ l j * a j n + c₁ l j * derivCoeff (a j) n +
        c₂ l j * derivCoeff (derivCoeff (a j)) n) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [symbol2_apply]
  simp only [derivCoeff]
  linear_combination -(c₂ l j * (n : ℂ)^2 * a j n) * Complex.I_sq

/-- Suppose `c₂ i j = 0` when `second j = false` and `(principal second c₁ c₂).det` is a unit.
For absolutely summable coefficients `a` and forcing `g` solving the raw system with symbol
`c₀ + i n c₁ − n² c₂`, every `derivCoeff (a j)` is absolutely summable. On the second-order
mask, `derivCoeff (derivCoeff (a j))` is also absolutely summable. The masked equation
reduces to `summable_moment2` with identity leading matrix. -/
theorem summable_moments {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hD : IsUnit (principal second c₁ c₂).det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n -
      PolynomialFace.rawEval (f l) a n - g l n = 0) :
    (∀ j, Summable fun n => ‖derivCoeff (a j) n‖) ∧
      ∀ j, second j = true → Summable fun n => ‖derivCoeff (derivCoeff (a j)) n‖ := by
  let r : Fin L → ℤ → ℂ := fun l n =>
    PolynomialFace.rawEval (f l) a n + g l n - ∑ j, c₀ l j * a j n
  let D := principal second c₁ c₂
  let B : Matrix (Fin L) (Fin L) ℂ := fun k j => if second k then (D⁻¹ * c₁) k j else 0
  let s := maskSeq second a
  let G : Fin L → ℤ → ℂ := maskSeq second (fun k n => ∑ l, D⁻¹ k l * r l n)
  have hr : ∀ l, Summable fun n => ‖r l n‖ := fun l =>
    summable_norm_sub (summable_norm_add (rawEval_realization (f l) ha).1 (hg l))
      (summable_matrix c₀ ha l)
  have hs : ∀ j, Summable fun n => ‖s j n‖ := summable_mask second ha
  have hG : ∀ k, Summable fun n => ‖G k n‖ :=
    summable_mask second (summable_matrix D⁻¹ hr)
  have hds : ∀ k n, derivCoeff (derivCoeff (s k)) n +
      ∑ j, B k j * derivCoeff (s j) n = G k n := by
    intro k n
    cases hk : second k
    · simp [s, G, maskSeq, B, hk, derivCoeff]
    · have he := principalDeriv_eq second c₀ c₁ c₂ hc₂ hD f hE k n
      have hsk : s k = a k := by funext n; simp [s, maskSeq, hk]
      rw [hsk]
      simpa only [principalDeriv, hk, ↓reduceIte, B, G, maskSeq, r, D] using
        (eq_sub_iff_add_eq.mp he)
  have hsE : ∀ l n, ∑ j, symbol2 0 B 1 n l j * s j n -
      PolynomialFace.rawEval (.C 0) s n - G l n = 0 := by
    intro l n
    rw [symbol_derivatives]
    simp only [Matrix.zero_apply, zero_mul, zero_add, Finset.sum_add_distrib]
    have hid : (∑ j, (1 : Matrix (Fin L) (Fin L) ℂ) l j *
        derivCoeff (derivCoeff (s j)) n) = derivCoeff (derivCoeff (s l)) n := by
      simpa only [Matrix.mulVec, dotProduct] using congrFun
        (Matrix.one_mulVec (fun j => derivCoeff (derivCoeff (s j)) n)) l
    rw [hid]
    simp only [PolynomialFace.rawEval, Rat.cast_zero, map_zero, Pi.single_zero, Pi.zero_apply,
      sub_zero]
    linear_combination hds l n
  have hs2 : ∀ j, Summable fun n => ‖derivCoeff (derivCoeff (s j)) n‖ :=
    summable_moment2 0 B 1 (by simp) (fun _ => .C 0) hs hG hsE
  have hs1 : ∀ j, Summable fun n => ‖derivCoeff (s j) n‖ := fun j =>
    summable_norm_of_summable_norm_derivCoeff (hs2 j)
  have hb : ∀ k, Summable fun n => ‖principalDeriv second a k n‖ := by
    intro k
    have ht := summable_norm_sub (summable_matrix D⁻¹ hr k)
      (summable_matrix (D⁻¹ * c₁) hs1 k)
    exact ht.congr fun n => congrArg norm
      (principalDeriv_eq second c₀ c₁ c₂ hc₂ hD f hE k n).symm
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · cases hj : second j
    · simpa only [principalDeriv, hj, Bool.false_eq_true, ↓reduceIte] using hb j
    · have hsj : s j = a j := by funext n; simp [s, maskSeq, hj]
      simpa only [hsj] using hs1 j
  · have hsj : s j = a j := by funext n; simp [s, maskSeq, hj]
    simpa only [hsj] using hs2 j

/-- The second derivative of the masked family is summable exactly from the masked moments. -/
private theorem summable_mask_second {L : ℕ} (second : Fin L → Bool)
    {a : Fin L → ℤ → ℂ}
    (h2 : ∀ j, second j = true → Summable fun n => ‖derivCoeff (derivCoeff (a j)) n‖)
    (j : Fin L) : Summable fun n => ‖derivCoeff (derivCoeff (maskSeq second a j)) n‖ := by
  cases hj : second j
  · simp only [maskSeq, hj, Bool.false_eq_true, ↓reduceIte, derivCoeff, mul_zero, norm_zero]
    exact summable_zero
  · rw [maskSeq_true second a j hj]
    exact h2 j hj

/-- Coefficient-form realization uses second moments only in the second-order columns. -/
private theorem realization_system_coeff {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (h1 : ∀ j, Summable fun n => ‖derivCoeff (a j) n‖)
    (h2 : ∀ j, second j = true → Summable fun n => ‖derivCoeff (derivCoeff (a j)) n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n -
      PolynomialFace.rawEval (f l) a n - g l n = 0) (l : Fin L) (t : ℝ) :
    ∑ j, (c₂ l j * realization (derivCoeff (derivCoeff (maskSeq second a j))) t +
        c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨hP, hPr⟩ := rawEval_realization (f l) ha
  have Hj : ∀ j ∈ (Finset.univ : Finset (Fin L)), HasSum
      (fun n : ℤ => c₂ l j * (derivCoeff (derivCoeff (maskSeq second a j)) n *
          Complex.exp (n * t * I)) +
        c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
        c₀ l j * (a j n * Complex.exp (n * t * I)))
      (c₂ l j * realization (derivCoeff (derivCoeff (maskSeq second a j))) t +
        c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) := fun j _ =>
    (((hasSum_realization (summable_mask_second second h2 j) t).mul_left (c₂ l j)).add
      ((hasSum_realization (h1 j) t).mul_left (c₁ l j))).add
      ((hasSum_realization (ha j) t).mul_left (c₀ l j))
  have H := ((hasSum_sum Hj).sub (hasSum_realization hP t)).sub (hasSum_realization (hg l) t)
  rw [← hPr t]
  refine H.unique (hasSum_zero.congr_fun fun n => ?_)
  have hj : ∀ j, c₂ l j * (derivCoeff (derivCoeff (maskSeq second a j)) n *
        Complex.exp (n * t * I)) +
      c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
      c₀ l j * (a j n * Complex.exp (n * t * I)) =
      (c₀ l j * a j n + c₁ l j * derivCoeff (a j) n +
        c₂ l j * derivCoeff (derivCoeff (a j)) n) * Complex.exp (n * t * I) := by
    intro j
    cases h : second j
    · simp only [hc₂ l j h, zero_mul]
      ring
    · rw [maskSeq_true second a j h]
      ring
  simp only [hj]
  rw [← Finset.sum_mul, ← symbol_derivatives, ← sub_mul, ← sub_mul, hE l n, zero_mul]

/-- Let `second : Fin L → Bool`, let `c₂ i j = 0` whenever `second j = false`, and let
`det (principal second c₁ c₂)` be a unit, where the principal matrix selects c₂ columns on the
mask and c₁ columns off it. Suppose a and g have absolutely summable norms and solve
`∑ j, μ(n)ₗⱼ aⱼₙ − f_l(a)ₙ − gₗₙ = 0`, with `μ(n) = c₀ + i n c₁ − n² c₂`.
Then their Fourier realizations are periodic, differentiable in every component and twice
differentiable on the mask, and solve `∑ j, (c₂ u_j'' + c₁ u_j' + c₀ u_j) − f_l(u) − G_l = 0`,
where `G_l = realization (g l)`. Off-mask terms `c₂ₗⱼ u_j''` vanish because c₂ₗⱼ is zero. -/
theorem system_transfer_mixed {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hD : IsUnit (principal second c₁ c₂).det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n -
      PolynomialFace.rawEval (f l) a n - g l n = 0) :
    (∀ j, Function.Periodic (realization (a j)) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (realization (a j))) ∧
    (∀ j, second j = true → Differentiable ℝ (deriv (realization (a j)))) ∧
    ∀ l (t : ℝ), ∑ j, (c₂ l j * deriv (deriv (realization (a j))) t +
        c₁ l j * deriv (realization (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨h1, h2⟩ := summable_moments second c₀ c₁ c₂ hc₂ hD f ha hg hE
  have hd : ∀ j, deriv (realization (a j)) = realization (derivCoeff (a j)) := fun j =>
    funext fun t => (hasDerivAt_realization (h1 j) t).deriv
  refine ⟨fun j => realization_periodic _,
    fun j t => (hasDerivAt_realization (h1 j) t).differentiableAt, ?_, fun l t => ?_⟩
  · intro j hj
    rw [hd j]
    exact fun t => (hasDerivAt_realization (h2 j hj) t).differentiableAt
  · have he := realization_system_coeff second c₀ c₁ c₂ hc₂ f ha hg h1 h2 hE l t
    have hdd (j : Fin L) : c₂ l j * realization (derivCoeff (derivCoeff (maskSeq second a j))) t =
        c₂ l j * deriv (deriv (realization (a j))) t := by
      cases hj : second j
      · simp only [hc₂ l j hj, zero_mul]
      · rw [maskSeq_true second a j hj]
        rw [hd j, (hasDerivAt_realization (h2 j hj) t).deriv]
    simpa only [hdd, ← hd] using he

/-- Let the matrices c₀, c₁, c₂ be real, let `c₂ i j = 0` whenever `second j = false`,
and let `det (principal second c₁ c₂)` be a unit, with c₂ columns on the mask and c₁ columns
off it. Let a and g have absolutely summable norms, let `a j (-n) = conj (a j n)`, and assume
the raw equations for `μ(n) = c₀ + i n c₁ − n² c₂`. Then the real realizations are periodic,
differentiable in every component and twice differentiable on the mask, and solve the real
matrix equation with `realRealization (g l)`. The forcing needs no conjugate symmetry.
Off-mask terms `c₂ₗⱼ u_j''` vanish because their coefficient is zero. -/
theorem system_transfer_mixed_real {L : ℕ} (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℝ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hD : IsUnit (principal second c₁ c₂).det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hsym : ∀ j n, a j (-n) = conj (a j n))
    (hE : ∀ l n, ∑ j, symbol2 (c₀.map Complex.ofReal) (c₁.map Complex.ofReal)
      (c₂.map Complex.ofReal) n l j * a j n - PolynomialFace.rawEval (f l) a n - g l n = 0) :
    (∀ j, Function.Periodic (realRealization (a j)) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (realRealization (a j))) ∧
    (∀ j, second j = true → Differentiable ℝ (deriv (realRealization (a j)))) ∧
    ∀ l (t : ℝ), ∑ j, (c₂ l j * deriv (deriv (realRealization (a j))) t +
        c₁ l j * deriv (realRealization (a j)) t + c₀ l j * realRealization (a j) t) -
      (f l).evalBanach (fun j => realRealization (a j) t) - realRealization (g l) t = 0 := by
  have hmap : principal second (c₁.map Complex.ofReal) (c₂.map Complex.ofReal) =
      (principal second c₁ c₂).map Complex.ofReal := by
    ext i j
    cases h : second j <;> simp [principal, h]
  have hD' : IsUnit (principal second (c₁.map Complex.ofReal) (c₂.map Complex.ofReal)).det := by
    rw [hmap]
    have hh := hD.map Complex.ofRealHom
    rwa [RingHom.map_det] at hh
  have hc₂' : ∀ i j, second j = false → (c₂.map Complex.ofReal) i j = 0 := by
    intro i j hj
    simp only [Matrix.map_apply, hc₂ i j hj, Complex.ofReal_zero]
  obtain ⟨_, hdiff, hdiff2, heq⟩ := system_transfer_mixed second _ _ _ hc₂' hD' f ha hg hE
  have hre : ∀ j t, HasDerivAt (realRealization (a j)) (deriv (realization (a j)) t).re t :=
    fun j t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hdiff j t).hasDerivAt
  have hd : ∀ j, deriv (realRealization (a j)) =
      fun t => (deriv (realization (a j)) t).re := fun j => funext fun t => (hre j t).deriv
  have hre2 : ∀ j, second j = true → ∀ t,
      HasDerivAt (fun t => (deriv (realization (a j)) t).re)
        (deriv (deriv (realization (a j))) t).re t := fun j hj t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hdiff2 j hj t).hasDerivAt
  have hdd : ∀ j, second j = true → ∀ t, deriv (deriv (realRealization (a j))) t =
      (deriv (deriv (realization (a j))) t).re := fun j hj t => by
    rw [hd j]
    exact (hre2 j hj t).deriv
  refine ⟨fun j => realRealization_periodic _,
    fun j t => (hre j t).differentiableAt, ?_, fun l t => ?_⟩
  · intro j hj
    rw [hd j]
    exact fun t => (hre2 j hj t).differentiableAt
  · have key := heq l t
    have hP : (f l).evalBanach (fun j => realization (a j) t) =
        (((f l).evalBanach (fun j => realRealization (a j) t) : ℝ) : ℂ) := by
      have hp := CompPoly.map_evalBanach Complex.ofRealAm (f l) (fun j => realRealization (a j) t)
      simp only [Complex.ofRealAm_coe] at hp
      rw [hp]
      exact congrArg _ (funext fun j => (ofReal_realRealization (hsym j) t).symm)
    rw [hP] at key
    have he := congrArg Complex.re key
    simp only [Complex.sub_re, Complex.re_sum, Complex.add_re, Matrix.map_apply,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at he
    have hterm (j : Fin L) : c₂ l j * deriv (deriv (realRealization (a j))) t =
        c₂ l j * (deriv (deriv (realization (a j))) t).re := by
      cases hj : second j
      · simp only [hc₂ l j hj, zero_mul]
      · rw [hdd j hj t]
    simp only [hterm]
    simpa only [hd, realRealization] using he

/-! ### Uniform-order corollaries -/

/-- **The transfer for second-order polynomial systems.** Let `c₀ c₁ c₂` be `L × L` complex
matrices with `det c₂` a unit, `f : Fin L → CompPoly L`, and `a g : Fin L → ℤ → ℂ` absolutely
summable with `∑ j, μ(n)_{lj} a_{j,n} − f_l(a)_n − g_{l,n} = 0` at every mode,
`μ(n) = c₀ + i n c₁ − n² c₂`. Then every realization `u_j = realization (a j)` is `2π`-periodic and
twice differentiable, and for every `t : ℝ`
`∑ j, (c₂_{lj} u_j''(t) + c₁_{lj} u_j'(t) + c₀_{lj} u_j(t)) − f_l(u(t)) − G_l(t) = 0`,
where `G_l = realization (g l)` is the Fourier realization of the forcing coefficients. -/
theorem system_transfer {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ) (hc₂ : IsUnit c₂.det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) :
    (∀ j, Function.Periodic (realization (a j)) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (realization (a j)) ∧ Differentiable ℝ (deriv (realization (a j)))) ∧
    ∀ l (t : ℝ), ∑ j, (c₂ l j * deriv (deriv (realization (a j))) t +
        c₁ l j * deriv (realization (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨hp, hd, hd2, heq⟩ := system_transfer_mixed (fun _ => true) c₀ c₁ c₂
    (by simp) (by change IsUnit c₂.det; exact hc₂) f ha hg hE
  exact ⟨hp, fun j => ⟨hd j, hd2 j rfl⟩, heq⟩

/-- For real matrices with invertible leading coefficient and conjugate-symmetric unknowns,
the real realizations are `2π`-periodic, twice differentiable, and solve the real polynomial
system. The forcing enters by its real realization and needs no conjugate symmetry. -/
theorem system_transfer_real {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℝ) (hc₂ : IsUnit c₂.det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hsym : ∀ j n, a j (-n) = conj (a j n))
    (hE : ∀ l n, ∑ j, symbol2 (c₀.map Complex.ofReal) (c₁.map Complex.ofReal)
      (c₂.map Complex.ofReal) n l j * a j n - PolynomialFace.rawEval (f l) a n - g l n = 0) :
    (∀ j, Function.Periodic (realRealization (a j)) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (realRealization (a j)) ∧
      Differentiable ℝ (deriv (realRealization (a j)))) ∧
    ∀ l (t : ℝ), ∑ j, (c₂ l j * deriv (deriv (realRealization (a j))) t +
        c₁ l j * deriv (realRealization (a j)) t + c₀ l j * realRealization (a j) t) -
      (f l).evalBanach (fun j => realRealization (a j) t) - realRealization (g l) t = 0 := by
  obtain ⟨hp, hd, hd2, heq⟩ := system_transfer_mixed_real (fun _ => true) c₀ c₁ c₂
    (by simp) (by change IsUnit c₂.det; exact hc₂) f ha hg hsym hE
  exact ⟨hp, fun j => ⟨hd j, hd2 j rfl⟩, heq⟩

/-- **The transfer for first-order polynomial systems** (`c₂ = 0`, `det c₁` a unit): the
realizations are `2π`-periodic and differentiable and solve
`∑ j, (c₁_{lj} u_j' + c₀_{lj} u_j) − f_l(u) − G_l = 0` on `ℝ`, where
`G_l = realization (g l)` is the Fourier realization of the forcing coefficients. -/
theorem system_transfer_first {L : ℕ} (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ) (hc₁ : IsUnit c₁.det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ 0 n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) :
    (∀ j, Function.Periodic (realization (a j)) (2 * Real.pi)) ∧
    (∀ j, Differentiable ℝ (realization (a j))) ∧
    ∀ l (t : ℝ), ∑ j, (c₁ l j * deriv (realization (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨hp, hd, _, heq⟩ := system_transfer_mixed (fun _ => false) c₀ c₁ 0
    (by simp) (by change IsUnit c₁.det; exact hc₁)
    f ha hg hE
  refine ⟨hp, hd, ?_⟩
  simpa only [Matrix.zero_apply, zero_mul, zero_add] using heq

end RadiiPolynomial.Fourier.SystemTransfer

end
