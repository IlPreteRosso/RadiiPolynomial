import RadiiPolynomial.Applications.Fourier.PolynomialSystem
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-!
# Fourier realization of polynomial systems

For any finite number of unknowns and rational polynomial nonlinearities, absolutely summable
coefficient solutions of a constant-coefficient first- or second-order system realize classical
`2π`-periodic solutions. Invertibility of the highest-order matrix is a sufficient condition
for bootstrapping the derivative moments at a common order for all components. With a singular
highest-order matrix, different components can have different orders; this left-inverse
bootstrap then does not apply, and mixed-order systems require a separate order treatment. The forcing is a raw coefficient family with summable norms; no reality assumption on
it is imposed. For real matrices and conjugate-symmetric unknowns, the real realization is
twice differentiable and solves the real equation with the real part of the forcing.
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

/-! ### (ii) The realization of a raw convolution polynomial -/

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

/-! ### The symbol and (i) the bootstrap -/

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
`|n| ≥ 2 (L B)²`. This sufficient uniform second-order condition excludes mixed-order systems
with singular `c₂`, whose components require separate order treatment. -/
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

/-! ### The coefficient form of the transfer -/

/-- The realizations satisfy the system with the derivative families in coefficient form. -/
private theorem realization_system_coeff {L : ℕ} (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (h1 : ∀ j, Summable fun n => ‖derivCoeff (a j) n‖)
    (h2 : ∀ j, Summable fun n => ‖derivCoeff (derivCoeff (a j)) n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ c₂ n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) (l : Fin L) (t : ℝ) :
    ∑ j, (c₂ l j * realization (derivCoeff (derivCoeff (a j))) t +
        c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨hP, hPr⟩ := rawEval_realization (f l) ha
  have Hj : ∀ j ∈ (Finset.univ : Finset (Fin L)), HasSum
      (fun n : ℤ => c₂ l j * (derivCoeff (derivCoeff (a j)) n * Complex.exp (n * t * I)) +
        c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
        c₀ l j * (a j n * Complex.exp (n * t * I)))
      (c₂ l j * realization (derivCoeff (derivCoeff (a j))) t +
        c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) := fun j _ =>
    (((hasSum_realization (h2 j) t).mul_left (c₂ l j)).add
      ((hasSum_realization (h1 j) t).mul_left (c₁ l j))).add
      ((hasSum_realization (ha j) t).mul_left (c₀ l j))
  have H := ((hasSum_sum Hj).sub (hasSum_realization hP t)).sub (hasSum_realization (hg l) t)
  rw [← hPr t]
  refine H.unique (hasSum_zero.congr_fun fun n => ?_)
  have hj : ∀ j, c₂ l j * (derivCoeff (derivCoeff (a j)) n * Complex.exp (n * t * I)) +
      c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
      c₀ l j * (a j n * Complex.exp (n * t * I)) =
      symbol2 c₀ c₁ c₂ n l j * a j n * Complex.exp (n * t * I) := fun j => by
    rw [symbol2_apply]
    simp only [derivCoeff]
    linear_combination (c₂ l j * (n : ℂ) ^ 2 * a j n * Complex.exp (n * t * I)) * Complex.I_sq
  simp only [hj]
  rw [← Finset.sum_mul, ← sub_mul, ← sub_mul, hE l n, zero_mul]

/-! ### The general transfer -/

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
  have h2 := summable_moment2 c₀ c₁ c₂ hc₂ f ha hg hE
  have h1 : ∀ j, Summable fun n => ‖derivCoeff (a j) n‖ := fun j =>
    summable_norm_of_summable_norm_derivCoeff (h2 j)
  have hd : ∀ j, deriv (realization (a j)) = realization (derivCoeff (a j)) := fun j =>
    funext fun s => (hasDerivAt_realization (h1 j) s).deriv
  refine ⟨fun j => realization_periodic _, fun j =>
    ⟨fun s => (hasDerivAt_realization (h1 j) s).differentiableAt, ?_⟩, fun l t => ?_⟩
  · rw [hd j]
    exact fun s => (hasDerivAt_realization (h2 j) s).differentiableAt
  · have hdd : ∀ j, deriv (realization (derivCoeff (a j))) t =
        realization (derivCoeff (derivCoeff (a j))) t := fun j =>
      (hasDerivAt_realization (h2 j) t).deriv
    simp only [hd, hdd]
    exact realization_system_coeff c₀ c₁ c₂ f ha hg h1 h2 hE l t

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
  have hc₂' : IsUnit (c₂.map Complex.ofReal).det := by
    have := hc₂.map Complex.ofRealHom
    rwa [RingHom.map_det] at this
  obtain ⟨_, hdiff, heq⟩ := system_transfer _ _ _ hc₂' f ha hg hE
  have hre : ∀ j s, HasDerivAt (realRealization (a j))
      (deriv (realization (a j)) s).re s := fun j s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hdiff j).1 s).hasDerivAt
  have hd : ∀ j, deriv (realRealization (a j)) =
      fun s => (deriv (realization (a j)) s).re := fun j => funext fun s => (hre j s).deriv
  have hre2 : ∀ j s, HasDerivAt (fun s => (deriv (realization (a j)) s).re)
      (deriv (deriv (realization (a j))) s).re s := fun j s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hdiff j).2 s).hasDerivAt
  have hdd : ∀ j s, deriv (deriv (realRealization (a j))) s =
      (deriv (deriv (realization (a j))) s).re := fun j s => by
    rw [hd j]
    exact (hre2 j s).deriv
  refine ⟨fun j => realRealization_periodic _, fun j => ⟨?_, ?_⟩, fun l t => ?_⟩
  · exact fun s => (hre j s).differentiableAt
  · rw [hd j]
    exact fun s => (hre2 j s).differentiableAt
  · have key := heq l t
    have hP : (f l).evalBanach (fun j => realization (a j) t) =
        (((f l).evalBanach (fun j => realRealization (a j) t) : ℝ) : ℂ) := by
      have := CompPoly.map_evalBanach Complex.ofRealAm (f l) (fun j => realRealization (a j) t)
      simp only [Complex.ofRealAm_coe] at this
      rw [this]
      exact congrArg _ (funext fun j => (ofReal_realRealization (hsym j) t).symm)
    rw [hP] at key
    have he := congrArg Complex.re key
    simp only [Complex.sub_re, Complex.re_sum, Complex.add_re, Matrix.map_apply,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at he
    simp only [hdd]
    simpa only [hd, realRealization] using he

/-! ### The first-order family (`c₂ = 0`, `det c₁` a unit) -/

/-- **The first-order bootstrap**: if `det c₁` is a unit and the coefficient equations of the
symbol `c₀ + i n c₁` hold, then `n aₙ` is absolutely summable (no absorption is needed).
Invertibility of `c₁` is a sufficient uniform first-order condition. -/
theorem summable_moment1 {L : ℕ} (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ) (hc₁ : IsUnit c₁.det)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ 0 n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) (k : Fin L) :
    Summable fun n => ‖derivCoeff (a k) n‖ := by
  have hD : c₁⁻¹ * c₁ = 1 := Matrix.nonsing_inv_mul c₁ hc₁
  obtain ⟨r, hr_def⟩ : ∃ r : Fin L → ℤ → ℂ, ∀ l n, r l n = PolynomialFace.rawEval (f l) a n + g l n :=
    ⟨_, fun _ _ => rfl⟩
  have hr : ∀ l, Summable fun n => ‖r l n‖ := fun l =>
    ((rawEval_realization (f l) ha).1.add (hg l)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => by rw [hr_def]; exact norm_add_le _ _
  obtain ⟨B₀, hB₀⟩ := Finite.exists_le
    (fun p : Fin L × Fin L => ‖c₁⁻¹ p.1 p.2‖ + ‖c₀ p.1 p.2‖)
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = max B₀ 0 := ⟨_, rfl⟩
  have hB : 0 ≤ B := hB_def ▸ le_max_right _ _
  have hBle : B₀ ≤ B := hB_def ▸ le_max_left _ _
  have hBD : ∀ k l, ‖c₁⁻¹ k l‖ ≤ B := fun k l => by
    have := hB₀ (k, l)
    linarith [norm_nonneg (c₀ k l)]
  have hB0 : ∀ k l, ‖c₀ k l‖ ≤ B := fun k l => by
    have := hB₀ (k, l)
    linarith [norm_nonneg (c₁⁻¹ k l)]
  obtain ⟨S, hS_def⟩ : ∃ S : ℤ → ℝ, ∀ n, S n = ∑ j, ‖a j n‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R : ℤ → ℝ, ∀ n, R n = ∑ l, ‖r l n‖ := ⟨_, fun _ => rfl⟩
  have hS : Summable S := (summable_sum fun j _ => ha j).congr fun n => (hS_def n).symm
  have hR : Summable R := (summable_sum fun l _ => hr l).congr fun n => (hR_def n).symm
  have hA : ∀ l (n : ℤ), ‖∑ j, c₁ l j * derivCoeff (a j) n‖ ≤ B * S n + ‖r l n‖ := by
    intro l n
    have e : ∑ j, c₁ l j * derivCoeff (a j) n = r l n - ∑ j, c₀ l j * a j n := by
      have h := hE l n
      simp only [symbol2_apply, Matrix.zero_apply, mul_zero, sub_zero] at h
      have e2 : ∑ j, (c₀ l j + n * I * c₁ l j) * a j n =
          ∑ j, c₀ l j * a j n + ∑ j, c₁ l j * derivCoeff (a j) n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [derivCoeff]; ring
      rw [hr_def]
      linear_combination h - e2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB0 l j) (norm_nonneg _))).trans_eq
        (by rw [hS_def, Finset.mul_sum]))) le_rfl
  have hk : ∀ n : ℤ, ‖derivCoeff (a k) n‖ ≤ B * (L * (B * S n) + R n) := by
    intro n
    refine (norm_le_of_mul_eq_one hD (fun j => derivCoeff (a j) n) k).trans ?_
    refine (Finset.sum_le_sum fun l _ => mul_le_mul (hBD k l) (hA l n) (norm_nonneg _) hB).trans_eq
      ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hR_def]
  exact (((hS.mul_left (L * B)).add hR).mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => (hk n).trans_eq (by ring)

/-- The coefficient form of the first-order transfer. -/
private theorem realization_system_coeff_first {L : ℕ} (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ)
    (f : Fin L → CompPoly L) {a g : Fin L → ℤ → ℂ}
    (ha : ∀ j, Summable fun n => ‖a j n‖) (hg : ∀ l, Summable fun n => ‖g l n‖)
    (h1 : ∀ j, Summable fun n => ‖derivCoeff (a j) n‖)
    (hE : ∀ l n, ∑ j, symbol2 c₀ c₁ 0 n l j * a j n - PolynomialFace.rawEval (f l) a n -
      g l n = 0) (l : Fin L) (t : ℝ) :
    ∑ j, (c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) -
      (f l).evalBanach (fun j => realization (a j) t) - realization (g l) t = 0 := by
  obtain ⟨hP, hPr⟩ := rawEval_realization (f l) ha
  have Hj : ∀ j ∈ (Finset.univ : Finset (Fin L)), HasSum
      (fun n : ℤ => c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
        c₀ l j * (a j n * Complex.exp (n * t * I)))
      (c₁ l j * realization (derivCoeff (a j)) t + c₀ l j * realization (a j) t) := fun j _ =>
    ((hasSum_realization (h1 j) t).mul_left (c₁ l j)).add
      ((hasSum_realization (ha j) t).mul_left (c₀ l j))
  have H := ((hasSum_sum Hj).sub (hasSum_realization hP t)).sub (hasSum_realization (hg l) t)
  rw [← hPr t]
  refine H.unique (hasSum_zero.congr_fun fun n => ?_)
  have hj : ∀ j, c₁ l j * (derivCoeff (a j) n * Complex.exp (n * t * I)) +
      c₀ l j * (a j n * Complex.exp (n * t * I)) =
      symbol2 c₀ c₁ 0 n l j * a j n * Complex.exp (n * t * I) := fun j => by
    rw [symbol2_apply, Matrix.zero_apply]
    simp only [derivCoeff]
    ring
  simp only [hj]
  rw [← Finset.sum_mul, ← sub_mul, ← sub_mul, hE l n, zero_mul]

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
  have h1 := summable_moment1 c₀ c₁ hc₁ f ha hg hE
  refine ⟨fun j => realization_periodic _,
    fun j s => (hasDerivAt_realization (h1 j) s).differentiableAt, fun l t => ?_⟩
  have hd : ∀ j, deriv (realization (a j)) t = realization (derivCoeff (a j)) t := fun j =>
    (hasDerivAt_realization (h1 j) t).deriv
  simp only [hd]
  exact realization_system_coeff_first c₀ c₁ f ha hg h1 hE l t

end RadiiPolynomial.Fourier.SystemTransfer

end
