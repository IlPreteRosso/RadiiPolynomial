import RadiiPolynomial.Applications.Fourier.SystemTransfer

/-!
# The inverse of a symbol of order two off a ball

For `μ(n) = c₀ + i n c₁ − n² c₂` (`symbol2`) with a Boolean mask `second`, columns of `c₂`
that vanish off the mask, and a left inverse `Pinv` of the principal matrix
`P = principal second c₁ c₂`, put `λ_j(n) = −n²` on the mask and `λ_j(n) = i n` off it. For
`n ≠ 0` the symbol factors as `μ(n) = (P + E(n)) · diag(λ(n))`, where
`E_ij(n) = −(i/n) c₁_ij − c₀_ij / n²` on the mask and `E_ij(n) = −(i/n) c₀_ij` off it.

For `|n| ≥ N₁ ≥ 1` the entries of `E(n)` are bounded by `symbol2ErrBound second c₀ c₁ N₁`, a
real matrix with rational entries for rational data. If `∑_l ∑_m ‖Pinv_im‖ ε_ml ≤ x_i ≤ θ < 1`,
then `μ(n)` is invertible and, for every vector `v`,
`‖(μ(n)⁻¹ v)_i‖ ≤ ρ_i(n) (‖(Pinv v)_i‖ + x_i / (1 − θ) · V)` with `V ≥ max_l ‖(Pinv v)_l‖` and
`ρ_i(n) = 1/n²` on the mask, `1/|n|` off it (`symbol2Decay`). The signed collection `Pinv v`
happens before any absolute value. This is the quantitative form of the absorption argument
inside `summable_moment2`.
-/

open scoped Matrix
open Complex (I)

noncomputable section

namespace RadiiPolynomial.Fourier.SystemTransfer

variable {L : ℕ}

/-! ### The data of the estimate -/

/-- **The entry bound of the error matrix at `N₁`**: `‖c₁_ij‖ / N₁ + ‖c₀_ij‖ / N₁²` on a
second-order column `j` and `‖c₀_ij‖ / N₁` off the mask. -/
def symbol2ErrBound (second : Fin L → Bool) (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ) (N₁ : ℕ) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => if second j then ‖c₁ i j‖ / N₁ + ‖c₀ i j‖ / (N₁ : ℝ) ^ 2 else ‖c₀ i j‖ / N₁

/-- **The decay of component `i` of `μ(n)⁻¹ v`**: `1 / n²` on the mask and `1 / |n|` off it. -/
def symbol2Decay (second : Fin L → Bool) (i : Fin L) (n : ℤ) : ℝ :=
  if second i then 1 / (n : ℝ) ^ 2 else 1 / |(n : ℝ)|

/-! ### Internal steps -/

/-- The column scaling `λ_j(n)`: `−n²` on the mask and `i n` off it. -/
private def symbol2Scale (second : Fin L → Bool) (n : ℤ) : Fin L → ℂ :=
  fun j => if second j then -((n : ℂ) ^ 2) else (n : ℂ) * I

/-- The error matrix `E(n)` of the factorization `μ(n) = (P + E(n)) diag(λ(n))`. -/
private def symbol2Err (second : Fin L → Bool) (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ) (n : ℤ) :
    Matrix (Fin L) (Fin L) ℂ :=
  fun i j => if second j then -(I / n) * c₁ i j - c₀ i j / (n : ℂ) ^ 2 else -(I / n) * c₀ i j

/-- For `n ≠ 0` the symbol factors as `(P + E(n)) diag(λ(n))`. -/
private theorem symbol2_eq_mul_diagonal (second : Fin L → Bool)
    (c₀ c₁ c₂ : Matrix (Fin L) (Fin L) ℂ) (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    {n : ℤ} (hn : n ≠ 0) :
    symbol2 c₀ c₁ c₂ n = (principal second c₁ c₂ + symbol2Err second c₀ c₁ n) *
      Matrix.diagonal (symbol2Scale second n) := by
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  ext i j
  rw [Matrix.mul_diagonal, Matrix.add_apply, symbol2_apply]
  cases h : second j
  · simp only [principal, symbol2Err, symbol2Scale, h, Bool.false_eq_true, ↓reduceIte, hc₂ i j h]
    linear_combination c₀ i j * Complex.I_sq + I * c₀ i j * div_mul_cancel₀ I hn'
  · simp only [principal, symbol2Err, symbol2Scale, h, ↓reduceIte]
    field_simp
    ring

/-- `1 ≤ N₁ ≤ |n|` forces `n ≠ 0`. -/
private theorem ne_zero_of_le_abs {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) :
    n ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by exact_mod_cast hN₁) hn)

/-- The real form of `N₁ ≤ |n|`. -/
private theorem natCast_le_abs {N₁ : ℕ} {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) :
    (N₁ : ℝ) ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast hn

/-- For `|n| ≥ N₁ ≥ 1` the error entries are bounded by `symbol2ErrBound` at `N₁`. -/
private theorem norm_symbol2Err_le (second : Fin L → Bool) (c₀ c₁ : Matrix (Fin L) (Fin L) ℂ)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) (i j : Fin L) :
    ‖symbol2Err second c₀ c₁ n i j‖ ≤ symbol2ErrBound second c₀ c₁ N₁ i j := by
  have hN : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hle := natCast_le_abs hn
  have h1 : ∀ c : ℂ, ‖-(I / n) * c‖ ≤ ‖c‖ / N₁ := fun c => by
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_intCast, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hN hle
  simp only [symbol2Err, symbol2ErrBound]
  split_ifs
  · refine (norm_sub_le _ _).trans (add_le_add (h1 _) ?_)
    rw [norm_div, norm_pow, Complex.norm_intCast]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hN 2)
      (pow_le_pow_left₀ hN.le hle 2)
  · exact h1 _

/-- The column scaling never vanishes for `n ≠ 0`. -/
private theorem symbol2Scale_ne_zero (second : Fin L → Bool) {n : ℤ} (hn : n ≠ 0) (j : Fin L) :
    symbol2Scale second n j ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simp only [symbol2Scale]
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero 2 hn')
  · exact mul_ne_zero hn' Complex.I_ne_zero

/-- The inverse of a modulus: `‖λ_i(n)‖⁻¹ = ρ_i(n)`. -/
private theorem symbol2Decay_eq (second : Fin L → Bool) (i : Fin L) (n : ℤ) :
    symbol2Decay second i n = ‖symbol2Scale second n i‖⁻¹ := by
  simp only [symbol2Decay, symbol2Scale]
  split_ifs
  · rw [norm_neg, norm_pow, Complex.norm_intCast, sq_abs, one_div]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, one_div]

/-- The decay is antitone in `|n|`: `ρ_i(n) ≤ ρ_i(N₁)` for `|n| ≥ N₁ ≥ 1`. -/
private theorem symbol2Decay_le (second : Fin L → Bool) (i : Fin L) {N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) : symbol2Decay second i n ≤ symbol2Decay second i N₁ := by
  have hN : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hle := natCast_le_abs hn
  simp only [symbol2Decay, Int.cast_natCast, Nat.abs_cast]
  split_ifs
  · rw [← sq_abs (n : ℝ)]
    exact one_div_le_one_div_of_le (pow_pos hN 2) (pow_le_pow_left₀ hN.le hle 2)
  · exact one_div_le_one_div_of_le hN hle

/-- **Absorption** for a perturbed left-invertible matrix: if `Pinv P = 1`, `(P + E) z = v`,
`‖E_ml‖ ≤ ε_ml`, `∑_l ∑_m ‖Pinv_im‖ ε_ml ≤ x_i ≤ θ < 1` and `V ≥ ‖(Pinv v)_l‖` for all `l`, then
`‖z_i‖ ≤ ‖(Pinv v)_i‖ + x_i / (1 − θ) · V`. -/
private theorem norm_le_of_add_mulVec_eq {P E Pinv : Matrix (Fin L) (Fin L) ℂ}
    (hPinv : Pinv * P = 1) {ε : Matrix (Fin L) (Fin L) ℝ} (hE : ∀ m l, ‖E m l‖ ≤ ε m l)
    {x : Fin L → ℝ} {θ : ℝ} (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * ε m l ≤ x i)
    (hxθ : ∀ i, x i ≤ θ) (hθ : θ < 1) {z v : Fin L → ℂ} (hz : (P + E) *ᵥ z = v) {V : ℝ}
    (hV : ∀ l, ‖(Pinv *ᵥ v) l‖ ≤ V) (i : Fin L) :
    ‖z i‖ ≤ ‖(Pinv *ᵥ v) i‖ + x i / (1 - θ) * V := by
  have hε : ∀ m l, 0 ≤ ε m l := fun m l => (norm_nonneg _).trans (hE m l)
  have hx0 : ∀ j, 0 ≤ x j := fun j => (Finset.sum_nonneg fun l _ => Finset.sum_nonneg
    fun m _ => mul_nonneg (norm_nonneg _) (hε m l)).trans (hx j)
  have hzv : z + (Pinv * E) *ᵥ z = Pinv *ᵥ v := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mul_add, hPinv, Matrix.add_mulVec, Matrix.one_mulVec]
  have : Nonempty (Fin L) := ⟨i⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_max fun l => ‖z l‖
  have hPE : ∀ j l, ‖(Pinv * E) j l‖ ≤ ∑ m, ‖Pinv j m‖ * ε m l := fun j l => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hE m l) (norm_nonneg _)
  have hcomp : ∀ j, ‖z j‖ ≤ ‖(Pinv *ᵥ v) j‖ + x j * ‖z l₀‖ := fun j => by
    have hj := congrFun hzv j
    rw [Pi.add_apply] at hj
    rw [eq_sub_of_add_eq hj]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun l => (∑ m, ‖Pinv j m‖ * ε m l) * ‖z l₀‖) fun l _ => ?_).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul (hPE j l) (hl₀ l) (norm_nonneg _)
        (Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (hε m l))
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hx j) (norm_nonneg _)
  have hZ : ‖z l₀‖ ≤ V / (1 - θ) := by
    rw [le_div_iff₀ (sub_pos.mpr hθ)]
    nlinarith [hcomp l₀, hV l₀, mul_le_mul_of_nonneg_right (hxθ l₀) (norm_nonneg (z l₀))]
  refine (hcomp i).trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hZ (hx0 i)

/-! ### The inverse off the ball -/

/-- The absorption bound gives `0 ≤ x_i`. -/
private theorem nonneg_of_symbol2ErrBound (second : Fin L → Bool)
    (c₀ c₁ Pinv : Matrix (Fin L) (Fin L) ℂ) {N₁ : ℕ} {x : Fin L → ℝ}
    (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * symbol2ErrBound second c₀ c₁ N₁ m l ≤ x i) (i : Fin L) :
    0 ≤ x i := by
  refine (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (norm_nonneg _) ?_).trans (hx i)
  simp only [symbol2ErrBound]
  split_ifs <;> positivity

/-- **The symbol is invertible off the ball**: under the absorption bound
`∑_l ∑_m ‖Pinv_im‖ ε_ml ≤ x_i ≤ θ < 1` with `ε = symbol2ErrBound second c₀ c₁ N₁`,
`det μ(n)` is a unit for every `|n| ≥ N₁`. -/
theorem isUnit_det_symbol2 (second : Fin L → Bool) (c₀ c₁ c₂ Pinv : Matrix (Fin L) (Fin L) ℂ)
    (hc₂ : ∀ i j, second j = false → c₂ i j = 0) (hPinv : Pinv * principal second c₁ c₂ = 1)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {x : Fin L → ℝ} {θ : ℝ}
    (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * symbol2ErrBound second c₀ c₁ N₁ m l ≤ x i)
    (hxθ : ∀ i, x i ≤ θ) (hθ : θ < 1) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) :
    IsUnit (symbol2 c₀ c₁ c₂ n).det := by
  have hn0 := ne_zero_of_le_abs hN₁ hn
  rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨w, hw0, hw⟩
  apply hw0
  have hz : (principal second c₁ c₂ + symbol2Err second c₀ c₁ n) *ᵥ
      (Matrix.diagonal (symbol2Scale second n) *ᵥ w) = 0 := by
    rw [Matrix.mulVec_mulVec, ← symbol2_eq_mul_diagonal second c₀ c₁ c₂ hc₂ hn0, hw]
  funext i
  have hi := norm_le_of_add_mulVec_eq hPinv (norm_symbol2Err_le second c₀ c₁ hN₁ hn) hx hxθ hθ
    hz (V := 0) (fun l => by simp) i
  simp only [Matrix.mulVec_zero, Pi.zero_apply, norm_zero, mul_zero, add_zero,
    norm_le_zero_iff, Matrix.mulVec_diagonal] at hi
  exact (mul_eq_zero.mp hi).resolve_left (symbol2Scale_ne_zero second hn0 i)

/-- **The inverse symbol on a vector**: for `|n| ≥ N₁`, every `v` and every
`V ≥ max_l ‖(Pinv v)_l‖`, `‖(μ(n)⁻¹ v)_i‖ ≤ ρ_i(n) (‖(Pinv v)_i‖ + x_i / (1 − θ) · V)`. -/
theorem norm_symbol2_inv_mulVec_le (second : Fin L → Bool)
    (c₀ c₁ c₂ Pinv : Matrix (Fin L) (Fin L) ℂ) (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hPinv : Pinv * principal second c₁ c₂ = 1) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {x : Fin L → ℝ}
    {θ : ℝ} (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * symbol2ErrBound second c₀ c₁ N₁ m l ≤ x i)
    (hxθ : ∀ i, x i ≤ θ) (hθ : θ < 1) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) (v : Fin L → ℂ)
    {V : ℝ} (hV : ∀ l, ‖(Pinv *ᵥ v) l‖ ≤ V) (i : Fin L) :
    ‖((symbol2 c₀ c₁ c₂ n)⁻¹ *ᵥ v) i‖ ≤
      symbol2Decay second i n * (‖(Pinv *ᵥ v) i‖ + x i / (1 - θ) * V) := by
  have hn0 := ne_zero_of_le_abs hN₁ hn
  have hz : (principal second c₁ c₂ + symbol2Err second c₀ c₁ n) *ᵥ
      (Matrix.diagonal (symbol2Scale second n) *ᵥ ((symbol2 c₀ c₁ c₂ n)⁻¹ *ᵥ v)) = v := by
    rw [Matrix.mulVec_mulVec, ← symbol2_eq_mul_diagonal second c₀ c₁ c₂ hc₂ hn0,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_det_symbol2 second c₀ c₁ c₂ Pinv hc₂ hPinv hN₁ hx hxθ hθ hn), Matrix.one_mulVec]
  have hi := norm_le_of_add_mulVec_eq hPinv (norm_symbol2Err_le second c₀ c₁ hN₁ hn) hx hxθ hθ
    hz hV i
  rw [Matrix.mulVec_diagonal, norm_mul] at hi
  rw [symbol2Decay_eq, inv_mul_eq_div,
    le_div_iff₀ (norm_pos_iff.mpr (symbol2Scale_ne_zero second hn0 i)), mul_comm]
  exact hi

/-- **The inverse symbol on a vector, uniformly off the ball**: the bound of
`norm_symbol2_inv_mulVec_le` with the decay `ρ_i(N₁)` in place of `ρ_i(n)`. -/
theorem norm_symbol2_inv_mulVec_le_uniform (second : Fin L → Bool)
    (c₀ c₁ c₂ Pinv : Matrix (Fin L) (Fin L) ℂ) (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hPinv : Pinv * principal second c₁ c₂ = 1) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {x : Fin L → ℝ}
    {θ : ℝ} (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * symbol2ErrBound second c₀ c₁ N₁ m l ≤ x i)
    (hxθ : ∀ i, x i ≤ θ) (hθ : θ < 1) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) (v : Fin L → ℂ)
    {V : ℝ} (hV : ∀ l, ‖(Pinv *ᵥ v) l‖ ≤ V) (i : Fin L) :
    ‖((symbol2 c₀ c₁ c₂ n)⁻¹ *ᵥ v) i‖ ≤
      symbol2Decay second i N₁ * (‖(Pinv *ᵥ v) i‖ + x i / (1 - θ) * V) :=
  (norm_symbol2_inv_mulVec_le second c₀ c₁ c₂ Pinv hc₂ hPinv hN₁ hx hxθ hθ hn v hV i).trans
    (mul_le_mul_of_nonneg_right (symbol2Decay_le second i hN₁ hn)
      (add_nonneg (norm_nonneg _) (mul_nonneg
        (div_nonneg (nonneg_of_symbol2ErrBound second c₀ c₁ Pinv hx i) (sub_pos.mpr hθ).le)
        ((norm_nonneg _).trans (hV i)))))

/-- **An entry of the inverse symbol, uniformly off the ball**: for `|n| ≥ N₁` and
`V ≥ max_l ‖Pinv_lj‖`, `‖μ(n)⁻¹_ij‖ ≤ ρ_i(N₁) (‖Pinv_ij‖ + x_i / (1 − θ) · V)`. -/
theorem norm_symbol2_inv_apply_le_uniform (second : Fin L → Bool)
    (c₀ c₁ c₂ Pinv : Matrix (Fin L) (Fin L) ℂ) (hc₂ : ∀ i j, second j = false → c₂ i j = 0)
    (hPinv : Pinv * principal second c₁ c₂ = 1) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {x : Fin L → ℝ}
    {θ : ℝ} (hx : ∀ i, ∑ l, ∑ m, ‖Pinv i m‖ * symbol2ErrBound second c₀ c₁ N₁ m l ≤ x i)
    (hxθ : ∀ i, x i ≤ θ) (hθ : θ < 1) {n : ℤ} (hn : (N₁ : ℤ) ≤ |n|) (i j : Fin L)
    {V : ℝ} (hV : ∀ l, ‖Pinv l j‖ ≤ V) :
    ‖(symbol2 c₀ c₁ c₂ n)⁻¹ i j‖ ≤
      symbol2Decay second i N₁ * (‖Pinv i j‖ + x i / (1 - θ) * V) := by
  have h := norm_symbol2_inv_mulVec_le_uniform second c₀ c₁ c₂ Pinv hc₂ hPinv hN₁ hx hxθ hθ
    hn (Pi.single j 1) (fun l => by rw [Matrix.mulVec_single_one]; exact hV l) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact h

end RadiiPolynomial.Fourier.SystemTransfer
