import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier
import RadiiPolynomial.Applications.Parameterization.HomologicalInverse

/-!
# The diagonal inverse in Fourier–Taylor homological equations

On the Fourier layer of Taylor index `α = (α₁, α₂) ∈ ℕ²`, the diagonal part of the
homological equation is `(L_α h)_k = (-i ω k - ⟨α, λ⟩) h_k` for `k ∈ ℤ`, with real
frequency `ω` and `⟨α, λ⟩ = α₁ λ₁ + α₂ λ₂`. If `Re λ₁ = Re λ₂ = R ≠ 0` and
`|α| = α₁ + α₂ ≥ 1`, its inverse divides each coefficient by this factor:

* `‖1 / (-i ω k - ⟨α, λ⟩)‖ ≤ 1 / (|α| |R|)` for every `k ∈ ℤ`;
* `‖L_α⁻¹‖ ≤ 1 / (|α| |R|)` on `ℓ¹_ν(ℤ)`, `‖h‖ = ∑_k |h_k| ν^|k|`, for every `ν > 0`;
* for a cutoff `M`, the inverse on `M < |α|`, extended by zero on `|α| ≤ M`,
  `(T x)_(α,k) = 1_(M < |α|) x_(α,k) / (-i ω k - ⟨α, λ⟩)` on the weighted ℓ¹ space over
  `ℕ² × ℤ` with weight `1 · ν^|k|`, satisfies `‖T‖ ≤ 1 / ((M + 1) |R|)`, uniformly in `α`.

Apply the shared Fourier-layer inverse at frequency `-ω` and shift `-⟨α, λ⟩`.
The real part of that shift is `- |α| R`, which gives the bound printed in the paper.
The symbol can depend jointly on both indices and need not factor as `b(α) g(k)`.

Source: M. Murray and J. D. Mireles James, Computer assisted proof of homoclinic chaos in the
spatial equilateral restricted four-body problem, J. Differential Equations 378 (2024)
559–609. The statement is Section 3.4, eq. (29) of the arXiv edition 2212.00930, which is the
edition that was read.

The scalar estimate (29) gives a uniform bound on the Taylor tail. The paper then uses a
Neumann series to invert `Id + L_α⁻¹ DF₀(a₀)`. That step lies outside this example. The non-product
lemma is for one concrete choice of parameters (`ω = 1`, `λ₁ = λ₂ = -1`). Two statements relate
the carrier to the space the paper prints: the tail norm is the nested sum over the Taylor
multi-index, `‖x‖ = ∑_α ∑_k |x_(α,k)| ν^|k|`, and the layer bound holds on nine components
under the maximum norm.

Contents (namespace `RadiiPolynomial.Parameterization.HomologicalInverse`):

* `den`, `symbol`: the factor `-i ω k - ⟨α, λ⟩` and its reciprocal.
* `norm_symbol_le`: the bound (29), `‖symbol‖ ≤ 1 / (|α| |R|)`, through `re_den`, `den_ne_zero`.
* `layerOp`: `L_α⁻¹` on `Layer ν = lpOneAlg ℤ (geomFiberZ ℂ ν)` as a `lpOneAlg.diagCLM`.
* `norm_layerOp_le`: `‖L_α⁻¹‖ ≤ 1 / (|α| |R|)`; coefficients in `toRealSeq_layerOp`.
* `den_mul_toRealSeq_layerOp`: `(-i ω k - ⟨α, λ⟩) (L_α⁻¹ h)_k = h_k`.
* `Tail ν`: `l1Product ℂ (fun _ => 1) (fun k => ν^|k|)` on `(ℕ × ℕ) × ℤ`
  (library `unitWeight` instance).
* `tailOp`: the extension by zero `T`, the diagonal of `tailSymbol`; coefficients in
  `toRealSeq_tailOp`.
* `norm_tailOp_le`: `‖T‖ ≤ 1 / ((M + 1) |R|)`.
* `toRealSeq_tailOp_of_le`, `den_mul_toRealSeq_tailOp`: `T` is zero on `|α| ≤ M` and inverts
  `L_α` on `|α| > M`.
* `scalarTail_norm_as_paper`: `‖x‖ = ∑_α ∑_k |x_(α,k)| ν^|k|` on `Tail ν`.
* `nineComponent_layer_bound`: `‖(L_α⁻¹ x_j)_j‖ ≤ (1 / (|α| |R|)) ‖x‖` on `Fin 9 → Layer ν`.
* `symbol_not_product`: at `ω = 1`, `λ₁ = λ₂ = -1` the symbol is not of the form `b(α) g(k)`.
* `norm_symbol_le_fails_without_hR`, `norm_symbol_le_fails_without_hal`: (29) fails without
  `R ≠ 0`, respectively without `|α| ≥ 1`.
* `resonance_without_hR`, `resonance_without_hal`: without them the factor can vanish.
* `layer_nonvacuity`, `tail_nonvacuity`: `ν = 2`, `ω = 1`, `λ = -1 ± i`, `M = 6` (example data).

-/

noncomputable section

namespace RadiiPolynomial.Parameterization.HomologicalInverse

open lpOneAlg

/-! ### The symbol and its bound -/

/-- The printed factor `-i ω k - ⟨α, λ⟩` with `⟨α, λ⟩ = α₁ λ₁ + α₂ λ₂`. -/
def den (omega : ℝ) (l1 l2 : ℂ) (al : ℕ × ℕ) (k : ℤ) : ℂ :=
  -Complex.I * omega * k - (al.1 * l1 + al.2 * l2)

/-- The symbol of `L_α⁻¹`: the reciprocal `1 / (-i ω k - ⟨α, λ⟩)`. -/
def symbol (omega : ℝ) (l1 l2 : ℂ) (al : ℕ × ℕ) (k : ℤ) : ℂ :=
  (den omega l1 l2 al k)⁻¹

/-- The constant part of the printed homological factor. -/
private def taylorShift (l1 l2 : ℂ) (al : ℕ × ℕ) : ℂ :=
  -(al.1 * l1 + al.2 * l2)

private theorem layerDenominator_eq_den (omega : ℝ) (l1 l2 : ℂ) (al : ℕ × ℕ) (k : ℤ) :
    layerDenominator (-omega) (taylorShift l1 l2 al) k = den omega l1 l2 al k := by
  simp [layerDenominator, taylorShift, den, sub_eq_add_neg]

private theorem taylorShift_re {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (al : ℕ × ℕ) :
    (taylorShift l1 l2 al).re = -(((al.1 : ℝ) + al.2) * R) := by
  simp [taylorShift, Complex.mul_re, h1, h2]
  ring

private theorem abs_re_taylorShift {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (al : ℕ × ℕ) : |(taylorShift l1 l2 al).re| = ((al.1 : ℝ) + al.2) * |R| := by
  rw [taylorShift_re h1 h2 al, abs_neg, abs_mul, abs_of_nonneg (by positivity)]

private theorem taylorShift_re_ne_zero {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) :
    (taylorShift l1 l2 al).re ≠ 0 := by
  have hdegree : (0 : ℝ) < (al.1 : ℝ) + al.2 := by
    exact_mod_cast (show 0 < al.1 + al.2 by omega)
  rw [taylorShift_re h1 h2 al, neg_ne_zero]
  exact mul_ne_zero hdegree.ne' hR

/-- The real part of the factor is `-(|α| R)`; `ω` real makes `-i ω k` purely imaginary. -/
theorem re_den (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (al : ℕ × ℕ) (k : ℤ) :
    (den omega l1 l2 al k).re = -(((al.1 : ℝ) + al.2) * R) := by
  rw [← layerDenominator_eq_den, layerDenominator_re, taylorShift_re h1 h2 al]

/-- The factor does not vanish (non-resonance from `R ≠ 0` and `|α| ≥ 1`). -/
theorem den_ne_zero (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) (k : ℤ) :
    den omega l1 l2 al k ≠ 0 := by
  rw [← layerDenominator_eq_den]
  exact layerDenominator_ne_zero (-omega) (taylorShift_re_ne_zero h1 h2 hR al hal) k

/-- The bound (29): `‖1 / (-i ω k - ⟨α, λ⟩)‖ ≤ 1 / (|α| |R|)`. -/
theorem norm_symbol_le (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) (k : ℤ) :
    ‖symbol omega l1 l2 al k‖ ≤ 1 / (((al.1 : ℝ) + al.2) * |R|) := by
  simpa only [layerDenominator_eq_den, symbol, abs_re_taylorShift h1 h2 al] using
    norm_layerDenominator_inv_le (-omega) (taylorShift_re_ne_zero h1 h2 hR al hal) k

/-! ### One Fourier layer -/

/-- `L_α⁻¹` on one Fourier layer for the paper's two-exponent symbol. -/
def layerOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) : Layer nu →L[ℂ] Layer nu :=
  inverse (-omega) (taylorShift_re_ne_zero h1 h2 hR al hal)

/-- Coefficient formula of `layerOp`. -/
theorem toRealSeq_layerOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R)
    (h2 : l2.re = R) (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) (x : Layer nu) (k : ℤ) :
    toRealSeq (layerOp nu omega h1 h2 hR al hal x) k = symbol omega l1 l2 al k * toRealSeq x k := by
  rw [layerOp, toRealSeq_inverse, layerDenominator_eq_den, symbol]

/-- Operator norm bound (29) for `layerOp`. -/
theorem norm_layerOp_le (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R)
    (h2 : l2.re = R) (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) :
    ‖layerOp nu omega h1 h2 hR al hal‖ ≤ 1 / (((al.1 : ℝ) + al.2) * |R|) := by
  simpa only [layerOp, abs_re_taylorShift h1 h2 al] using
    norm_inverse_le (-omega) (taylorShift_re_ne_zero h1 h2 hR al hal)

/-- Inverse property on coefficients: `(-i ω k - ⟨α, λ⟩) (L_α⁻¹ h)_k = h_k`. -/
theorem den_mul_toRealSeq_layerOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ}
    (h1 : l1.re = R) (h2 : l2.re = R) (hR : R ≠ 0) (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2)
    (x : Layer nu) (k : ℤ) :
    den omega l1 l2 al k * toRealSeq (layerOp nu omega h1 h2 hR al hal x) k = toRealSeq x k := by
  simpa only [layerOp, layerDenominator_eq_den] using
    layerDenominator_mul_toRealSeq_inverse (-omega) (taylorShift_re_ne_zero h1 h2 hR al hal) x k

/-! ### The two-index tail -/

/-- The ambient Fourier–Taylor space for `tailOp` has index `(α, k) ∈ ℕ² × ℤ` and weight
`1 · ν^|k|` (library `prodWeight`), so
`‖x‖ = ∑_α ∑_k |x_(α,k)| ν^|k| = ∑_α ‖x_α‖_(1,ν)`. -/
abbrev Tail (nu : PosReal) :=
  l1Product ℂ (fun _ : ℕ × ℕ => (1 : ℝ)) (fun k : ℤ => (nu : ℝ) ^ k.natAbs)

/-- The tail weight depends on the Fourier index only. -/
theorem tailWeight_apply (nu : PosReal) (al : ℕ × ℕ) (k : ℤ) :
    prodWeight (fun _ : ℕ × ℕ => (1 : ℝ)) (fun k : ℤ => (nu : ℝ) ^ k.natAbs) (al, k)
      = (nu : ℝ) ^ k.natAbs := by
  simp only [prodWeight_apply, one_mul]

/-- The tail symbol: the layer symbol when `M < |α|`, and `0` otherwise. -/
def tailSymbol (omega : ℝ) (l1 l2 : ℂ) (M : ℕ) (p : (ℕ × ℕ) × ℤ) : ℂ :=
  if M < p.1.1 + p.1.2 then symbol omega l1 l2 p.1 p.2 else 0

theorem norm_tailSymbol_le (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (M : ℕ) (p : (ℕ × ℕ) × ℤ) :
    ‖tailSymbol omega l1 l2 M p‖ ≤ 1 / (((M : ℝ) + 1) * |R|) := by
  have hR' : 0 < |R| := abs_pos.mpr hR
  unfold tailSymbol
  split_ifs with h
  · have hM : (M : ℝ) + 1 ≤ (p.1.1 : ℝ) + p.1.2 := by
      exact_mod_cast (show M + 1 ≤ p.1.1 + p.1.2 by omega)
    refine (norm_symbol_le omega h1 h2 hR p.1 (by omega) p.2).trans ?_
    exact one_div_le_one_div_of_le (mul_pos (by positivity) hR')
      (mul_le_mul_of_nonneg_right hM hR'.le)
  · rw [norm_zero]
    positivity

/-- The tail operator `(T x)_(α,k) = 1_(M < |α|) x_(α,k) / (-i ω k - ⟨α, λ⟩)`. -/
def tailOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R) (h2 : l2.re = R)
    (hR : R ≠ 0) (M : ℕ) : Tail nu →L[ℂ] Tail nu :=
  diagCLM (G := WeightedScalar ℂ
      (prodWeight (fun _ : ℕ × ℕ => (1 : ℝ)) (fun k : ℤ => (nu : ℝ) ^ k.natAbs)))
    (tailSymbol omega l1 l2 M) (1 / (((M : ℝ) + 1) * |R|)) (norm_tailSymbol_le omega h1 h2 hR M)

/-- Coefficient formula of `tailOp`. -/
theorem toRealSeq_tailOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R)
    (h2 : l2.re = R) (hR : R ≠ 0) (M : ℕ) (x : Tail nu) (al : ℕ × ℕ) (k : ℤ) :
    toRealSeq (tailOp nu omega h1 h2 hR M x) (al, k) =
      (if M < al.1 + al.2 then symbol omega l1 l2 al k else 0) * toRealSeq x (al, k) :=
  toRealSeq_diagCLM _ _ _ x (al, k)

/-- The head block `|α| ≤ M` is sent to zero. -/
theorem toRealSeq_tailOp_of_le (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R)
    (h2 : l2.re = R) (hR : R ≠ 0) (M : ℕ) (x : Tail nu) (al : ℕ × ℕ) (k : ℤ)
    (hal : al.1 + al.2 ≤ M) :
    toRealSeq (tailOp nu omega h1 h2 hR M x) (al, k) = 0 := by
  rw [toRealSeq_tailOp, ite_eq_right (not_lt.mpr hal), zero_mul]

/-- Inverse property on the tail block `M < |α|`. -/
theorem den_mul_toRealSeq_tailOp (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ}
    (h1 : l1.re = R) (h2 : l2.re = R) (hR : R ≠ 0) (M : ℕ) (x : Tail nu) (al : ℕ × ℕ) (k : ℤ)
    (hal : M < al.1 + al.2) :
    den omega l1 l2 al k * toRealSeq (tailOp nu omega h1 h2 hR M x) (al, k) =
      toRealSeq x (al, k) := by
  rw [toRealSeq_tailOp, ite_eq_left hal, symbol, ← mul_assoc,
    mul_inv_cancel₀ (den_ne_zero omega h1 h2 hR al (by omega) k), one_mul]

/-- Operator norm bound `‖T‖ ≤ 1 / ((M + 1) |R|)`, uniform in `α`. -/
theorem norm_tailOp_le (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ} (h1 : l1.re = R)
    (h2 : l2.re = R) (hR : R ≠ 0) (M : ℕ) :
    ‖tailOp nu omega h1 h2 hR M‖ ≤ 1 / (((M : ℝ) + 1) * |R|) :=
  norm_diagCLM_le _ _ _ (by positivity)

theorem scalarTail_norm_as_paper (nu : PosReal) (x : Tail nu) :
    ‖x‖ = ∑' al : ℕ × ℕ, ∑' k : ℤ, ‖toRealSeq x (al,k)‖ * (nu : ℝ)^k.natAbs := by
  rw [norm_eq_tsum, (summable_norm x).tsum_prod]
  apply tsum_congr
  intro al
  apply tsum_congr
  intro k
  rw [norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight, tailWeight_apply]

theorem nineComponent_layer_bound (nu : PosReal) (omega : ℝ) {l1 l2 : ℂ} {R : ℝ}
    (h1 : l1.re = R) (h2 : l2.re = R) (hR : R ≠ 0)
    (al : ℕ × ℕ) (hal : 1 ≤ al.1 + al.2) (x : Fin 9 → Layer nu) :
    ‖fun j : Fin 9 => layerOp nu omega h1 h2 hR al hal (x j)‖ ≤
      (1 / (((al.1 : ℝ) + al.2) * |R|)) * ‖x‖ := by
  let C : ℝ := 1 / (((al.1 : ℝ) + al.2) * |R|)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).mpr
  intro j
  exact ((layerOp nu omega h1 h2 hR al hal).le_of_opNorm_le (norm_layerOp_le nu omega h1 h2 hR al hal) (x j)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) hc)

/-! ### The symbol is not a product -/

theorem den_one_neg_one_10_0 : den 1 (-1) (-1) (1, 0) 0 = 1 := by
  simp only [den]; push_cast; ring

theorem den_one_neg_one_20_1 : den 1 (-1) (-1) (2, 0) 1 = 2 - Complex.I := by
  simp only [den]; push_cast; ring

theorem den_one_neg_one_10_1 : den 1 (-1) (-1) (1, 0) 1 = 1 - Complex.I := by
  simp only [den]; push_cast; ring

theorem den_one_neg_one_20_0 : den 1 (-1) (-1) (2, 0) 0 = 2 := by
  simp only [den]; push_cast; ring

/-- At `ω = 1`, `λ₁ = λ₂ = -1` the symbol is not `b(α) g(k)`: the 2×2 determinant on
`α ∈ {(1,0), (2,0)}`, `k ∈ {0, 1}` is nonzero. -/
theorem symbol_not_product :
    ¬ ∃ (b : ℕ × ℕ → ℂ) (g : ℤ → ℂ), ∀ al k, symbol 1 (-1) (-1) al k = b al * g k := by
  rintro ⟨b, g, h⟩
  have hdet : symbol 1 (-1) (-1) (1, 0) 0 * symbol 1 (-1) (-1) (2, 0) 1
      = symbol 1 (-1) (-1) (1, 0) 1 * symbol 1 (-1) (-1) (2, 0) 0 := by
    rw [h, h, h, h]
    ring
  simp only [symbol] at hdet
  rw [den_one_neg_one_10_0, den_one_neg_one_20_1, den_one_neg_one_10_1, den_one_neg_one_20_0,
    ← mul_inv, ← mul_inv, inv_inj] at hdet
  have him := congrArg Complex.im hdet
  norm_num [Complex.mul_im] at him

/-! ### Controls: the hypotheses of the bound are needed -/

/-- Without `R ≠ 0` the bound fails: `λ₁ = λ₂ = i`, `α = (1,0)`, `k = 0` give
`‖symbol‖ = ‖i‖ = 1` while the right side is `1 / 0 = 0`. -/
theorem norm_symbol_le_fails_without_hR :
    ¬ ∀ (omega : ℝ) (l1 l2 : ℂ) (R : ℝ) (al : ℕ × ℕ) (k : ℤ),
      l1.re = R → l2.re = R → 1 ≤ al.1 + al.2 →
        ‖symbol omega l1 l2 al k‖ ≤ 1 / (((al.1 : ℝ) + al.2) * |R|) := by
  intro h
  have h0 := h 1 Complex.I Complex.I 0 (1, 0) 0 Complex.I_re Complex.I_re (by norm_num)
  have hd : den 1 Complex.I Complex.I (1, 0) 0 = -Complex.I := by
    simp only [den]; push_cast; ring
  rw [symbol, hd, inv_neg, Complex.inv_I, neg_neg, Complex.norm_I] at h0
  norm_num at h0

/-- Second control. Without `1 ≤ |α|` the bound fails: `α = (0,0)`, `ω = 1`, `k = 1`,
`λ₁ = λ₂ = -1` give `‖symbol‖ = ‖i‖ = 1` while the right side is `1 / 0 = 0`. -/
theorem norm_symbol_le_fails_without_hal :
    ¬ ∀ (omega : ℝ) (l1 l2 : ℂ) (R : ℝ) (al : ℕ × ℕ) (k : ℤ),
      l1.re = R → l2.re = R → R ≠ 0 →
        ‖symbol omega l1 l2 al k‖ ≤ 1 / (((al.1 : ℝ) + al.2) * |R|) := by
  intro h
  have h0 := h 1 (-1) (-1) (-1) (0, 0) 1 (by norm_num) (by norm_num) (by norm_num)
  have hd : den 1 (-1) (-1) (0, 0) 1 = -Complex.I := by
    simp only [den]; push_cast; ring
  rw [symbol, hd, inv_neg, Complex.inv_I, neg_neg, Complex.norm_I] at h0
  norm_num at h0

/-- Resonance, independent of the convention `1 / 0 = 0`. With zero real part the factor can
vanish, so `L_α` need not be invertible: `λ₁ = λ₂ = i`, `ω = 1`, `α = (1,0)`, `k = -1`. -/
theorem resonance_without_hR : den 1 Complex.I Complex.I (1, 0) (-1) = 0 := by
  simp only [den]; push_cast; ring

/-- Resonance at the zero multi-index. At `α = 0`, `k = 0` the factor vanishes for every
frequency and every pair of exponents. -/
theorem resonance_without_hal (omega : ℝ) (l1 l2 : ℂ) : den omega l1 l2 (0, 0) 0 = 0 := by
  simp [den]

/-! ### Non-vacuity at `ν = 2`, `ω = 1`, `λ = -1 ± i`, `M = 6` -/

/-- The radius `ν = 2`. -/
def nuTwo : PosReal := ⟨2, by norm_num⟩

theorem re_lamOne : ((-1 : ℂ) + Complex.I).re = -1 := by simp

theorem re_lamTwo : ((-1 : ℂ) - Complex.I).re = -1 := by simp

theorem den_lam_11_0 : den 1 (-1 + Complex.I) (-1 - Complex.I) (1, 1) 0 = 2 := by
  simp only [den]; push_cast; ring

theorem den_lam_44_0 : den 1 (-1 + Complex.I) (-1 - Complex.I) (4, 4) 0 = 8 := by
  simp only [den]; push_cast; ring

/-- Layer: `α = (1,1)`, the bound evaluates to `1/2`, and the image of the atom `e_0` has
coefficient `1/2` at `k = 0`. -/
theorem layer_nonvacuity :
    ‖layerOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) (1, 1) (by norm_num)‖ ≤ 1 / 2 ∧
      toRealSeq (layerOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) (1, 1) (by norm_num)
        (single 0 (1 : ℂ))) 0 = 1 / 2 := by
  constructor
  · refine (norm_layerOp_le nuTwo 1 re_lamOne re_lamTwo _ (1, 1) _).trans ?_
    norm_num
  · have h := den_mul_toRealSeq_layerOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) (1, 1)
      (by norm_num) (single 0 (1 : ℂ)) 0
    rw [toRealSeq_single, ite_eq_left rfl, den_lam_11_0] at h
    linear_combination h / 2

/-- Tail: cutoff `M = 6`, the bound evaluates to `1/7`; the atom at `((4,4), 0)` maps
to coefficient `1/8`, and the atom at `((3,3), 0)` (head block) maps to `0`. -/
theorem tail_nonvacuity :
    ‖tailOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) 6‖ ≤ 1 / 7 ∧
      toRealSeq (tailOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) 6
        (single ((4, 4), 0) (1 : ℂ))) ((4, 4), 0) = 1 / 8 ∧
      toRealSeq (tailOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) 6
        (single ((3, 3), 0) (1 : ℂ))) ((3, 3), 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_tailOp_le nuTwo 1 re_lamOne re_lamTwo _ 6).trans ?_
    norm_num
  · have h := den_mul_toRealSeq_tailOp nuTwo 1 re_lamOne re_lamTwo (by norm_num) 6
      (single ((4, 4), 0) (1 : ℂ)) (4, 4) 0 (by norm_num)
    rw [toRealSeq_single, ite_eq_left rfl, den_lam_44_0] at h
    linear_combination h / 8
  · exact toRealSeq_tailOp_of_le nuTwo 1 re_lamOne re_lamTwo _ 6 _ (3, 3) 0 (by norm_num)

end RadiiPolynomial.Parameterization.HomologicalInverse
