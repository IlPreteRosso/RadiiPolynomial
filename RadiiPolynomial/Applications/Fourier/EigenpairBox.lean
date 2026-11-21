import RadiiPolynomial.Core.BlockPolynomial
import RadiiPolynomial.Applications.Fourier.Eigenpair

/-!
# The bordered eigenpair in a box with two radii

The bordered map `G = eigenMap : XR × ℝ → XR × ℝ` of `Applications/Fourier/Eigenpair` has two
components of different kinds, the eigenvector `v ∈ XR` and the eigenvalue `λ ∈ ℝ`. In the box
`B̄(v̄, rv) × B̄(lbar, rl)` about the centre `(v̄, lbar)`, the box theorem on a product of two
spaces with the preconditioner `id`, in its derivative form (`box_zero_of_prodPoly`) and in its
remainder form (`box_zero_of_prodPoly_remainder`), bounds the four blocks of `id - DG`
separately.

* At the centre, `id - DG(ȳ) = (id - B₀) - (DG(ȳ) - B₀)`. The blocks of `id - B₀` are bounded by
  the hypotheses of the `Z₀` face (`norm_id_sub_eigenB0_fst_inl_le` and the three others), and
  `DG(ȳ) - B₀` has zero `λ`-column (`quadDeriv_sub_eigenB0_apply_zero_mk`), so the `Z₁` bound
  enters the first column only (`norm_id_sub_quadDeriv_fst_inl_le` and the three others).
* The variation of `DG` is counted slot by slot on the eight bilinear terms of `Bil_G`
  (`prodTerms`): the slot pair `(λ, v)`, one slot in each component (the term `λ v`), with the
  labels `max(sM, t)` in the vector row and `sψ` in the scalar row
  (`norm_BilG_fst_scalar_vec_le`, `abs_BilG_snd_scalar_vec_le`); the pair `(v, v)` with the labels
  `sm` and `|c|` (`norm_BilG_fst_vec_vec_le`, `abs_BilG_snd_vec_vec_le`); a `λ`-slot in the second
  argument contributes nothing (`BilG_apply_zero_mk`).

`existsUnique_eigenMap_eq_zero_box` gives exactly one zero of `G` in the box under the rows
`y + K r ≤ r` and `K r < r` of the block matrix `K` of `id - DG` on the box
(`box_zero_of_prodPoly`). `existsUnique_eigenMap_eq_zero_box_remainder` gives it under two
invariance rows, which bound the value of `Bil_G` at the increments (`r_λ r_v` for the slot pair
`(λ, v)`, `r_v²` for `(v, v)`), and two contraction rows `K η < η` at a weight `η = (η_v, η_λ)`
(`box_zero_of_prodPoly_remainder`); the second-order part of the rows `y + K r ≤ r` is twice that
of the invariance rows.
`existsUnique_eigen_of_existsUnique_eigenMap_eq_zero` turns exactly one zero of `G` in a set into
exactly one solution of (E1), (E2) in that set. The conclusion is existence and uniqueness in the
closed box: it gives neither a zero in an open ball nor the invertibility of `DG` at the zero.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.Fourier.Eigenpair

open RadiiPolynomial.WeightedLp

section Blocks

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
  [NormedSpace ℝ F₁] [NormedSpace ℝ F₂]

private theorem fst_comp_inl_apply (D : E₁ × E₂ →L[ℝ] F₁ × F₂) (x : E₁) :
    (ContinuousLinearMap.fst ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inl ℝ E₁ E₂) x = (D (x, 0)).1 :=
  rfl

private theorem fst_comp_inr_apply (D : E₁ × E₂ →L[ℝ] F₁ × F₂) (η : E₂) :
    (ContinuousLinearMap.fst ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inr ℝ E₁ E₂) η = (D (0, η)).1 :=
  rfl

private theorem snd_comp_inl_apply (D : E₁ × E₂ →L[ℝ] F₁ × F₂) (x : E₁) :
    (ContinuousLinearMap.snd ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inl ℝ E₁ E₂) x = (D (x, 0)).2 :=
  rfl

private theorem snd_comp_inr_apply (D : E₁ × E₂ →L[ℝ] F₁ × F₂) (η : E₂) :
    (ContinuousLinearMap.snd ℝ F₁ F₂ ∘L D ∘L ContinuousLinearMap.inr ℝ E₁ E₂) η = (D (0, η)).2 :=
  rfl

/-- A block of an operator is bounded by its norm. -/
private theorem norm_comp_comp_le {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (P : F₁ × F₂ →L[ℝ] G) (Q : H →L[ℝ] E₁ × E₂)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (D : E₁ × E₂ →L[ℝ] F₁ × F₂) : ‖P ∘L D ∘L Q‖ ≤ ‖D‖ :=
  (P.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans
    ((D.opNorm_comp_le Q).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)))

end Blocks

private theorem norm_mk_zero_right {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (a : F) : ‖(a, (0 : G))‖ = ‖a‖ := by
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg a)]

private theorem norm_mk_zero_left {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (b : G) : ‖((0 : F), b)‖ = ‖b‖ := by
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg b)]

section Slots

/-! ### The bilinear part slot by slot -/

variable {M : Type*} [InvolutiveNeg M] [DecidableEq M] {w : M → ℝ} [PosWeight w]

local notation "X" => WeightedLp M (WeightedScalar ℂ w) 2

variable (hw : ∀ n, w (-n) = w n) (h1 : ∀ n, 1 ≤ w n)

/-- The second argument enters through its vector component only: `Bil_G(y, (0, η)) = 0`. -/
theorem BilG_apply_zero_mk (D : EigenData hw) (y : realSub (p := 2) hw × ℝ) (η : ℝ) :
    BilG hw h1 D y (0, η) = 0 := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [coe_BilG_fst]
    simp only [ZeroMemClass.coe_zero, map_zero, smul_zero, neg_zero, zero_smul, add_zero,
      Prod.fst_zero]
  · rw [BilG_snd]
    simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, neg_zero, add_zero, Prod.snd_zero]

/-- The slot pair `(λ, v)` in the vector row: `‖Bil_G((0, l), (v, 0))₁‖ ≤ max(sM, t) |l| ‖v‖`. -/
theorem norm_BilG_fst_scalar_vec_le (D : EigenData hw) {sM t : ℝ} (hMv : ‖D.Mv‖ ≤ sM)
    (ht : ∀ n, ‖tailSymbol (↑D.S : Set M) (fun n => D.μ n - (D.lbar : ℂ)) n‖ ≤ t) (l : ℝ)
    (v : realSub (p := 2) hw) : ‖(BilG hw h1 D (0, l) (v, 0)).1‖ ≤ max sM t * |l| * ‖v‖ := by
  rw [← Submodule.norm_coe, coe_BilG_fst]
  dsimp only
  simp only [ZeroMemClass.coe_zero, map_zero, zero_apply, zero_smul, add_zero, norm_neg,
    norm_smul, Real.norm_eq_abs]
  rw [mul_comm (max sM t), mul_assoc, ← Submodule.norm_coe v]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _
    (norm_eigenBilOp_le D.toEigenRaw (by rw [← ContinuousLinearMap.comp_assoc, D.hPMv]) hMv ht) _)
    (abs_nonneg l)

/-- The slot pair `(v, v)` in the vector row: `‖Bil_G((v, 0), (v', 0))₁‖ ≤ sm ‖v‖ ‖v'‖`. -/
theorem norm_BilG_fst_vec_vec_le (D : EigenData hw) {sm : ℝ} (hmn : ‖D.mv‖ ≤ sm)
    (v v' : realSub (p := 2) hw) : ‖(BilG hw h1 D (v, 0) (v', 0)).1‖ ≤ sm * ‖v‖ * ‖v'‖ := by
  rw [← Submodule.norm_coe, coe_BilG_fst]
  dsimp only
  simp only [zero_smul, neg_zero, zero_add, norm_smul, Real.norm_eq_abs]
  rw [mul_comm, mul_assoc]
  exact mul_le_mul hmn ((abs_pairing_le h1 _ _).trans_eq (by rw [Submodule.norm_coe,
    Submodule.norm_coe])) (abs_nonneg _) ((norm_nonneg _).trans hmn)

/-- The slot pair `(λ, v)` in the scalar row: `|Bil_G((0, l), (v, 0))₂| ≤ sψ |l| ‖v‖`. -/
theorem abs_BilG_snd_scalar_vec_le (D : EigenData hw) {sψ : ℝ} (hψn : ‖D.ψ‖ ≤ sψ) (l : ℝ)
    (v : realSub (p := 2) hw) : |(BilG hw h1 D (0, l) (v, 0)).2| ≤ sψ * |l| * ‖v‖ := by
  rw [BilG_snd]
  dsimp only
  simp only [ZeroMemClass.coe_zero, map_zero, zero_apply, mul_zero, add_zero, abs_neg, abs_mul]
  rw [mul_comm sψ, mul_assoc, ← Submodule.norm_coe v]
  exact mul_le_mul_of_nonneg_left ((abs_pairing_le h1 _ _).trans (mul_le_mul hψn
    (norm_headProj_apply_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hψn))) (abs_nonneg l)

/-- The slot pair `(v, v)` in the scalar row: `|Bil_G((v, 0), (v', 0))₂| ≤ |c| ‖v‖ ‖v'‖`. -/
theorem abs_BilG_snd_vec_vec_le (D : EigenData hw) (v v' : realSub (p := 2) hw) :
    |(BilG hw h1 D (v, 0) (v', 0)).2| ≤ |D.c| * ‖v‖ * ‖v'‖ := by
  rw [BilG_snd]
  dsimp only
  simp only [zero_mul, neg_zero, zero_add, abs_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_pairing_le h1 _ _).trans_eq (by rw [Submodule.norm_coe,
    Submodule.norm_coe])) (abs_nonneg _)

end Slots

section Family

variable {M : Type*} [AddCommGroup M] [DecidableEq M] {w : M → ℝ} [PosWeight w]

local notation "X" => WeightedLp M (WeightedScalar ℂ w) 2

variable (hw : ∀ n, w (-n) = w n) (h1 : ∀ n, 1 ≤ w n) {Kc : ℝ}
  (h : RowBound (FiberTrivialization.weight (E := WeightedScalar ℂ w)) 2 Kc)

/-! ### The central defect `id - B₀`, block by block -/

/-- The block `(v, v)` of `id - B₀`: `x ↦ P_S x - Mv (eigenHeadJac x) - 2 b(v̄, P_S x) mv`,
bounded by `z₁₁` from `hE₁₁`. -/
theorem norm_id_sub_eigenB0_fst_inl_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) {z₁₁ : ℝ}
    (hE₁₁ : ∀ x ∈ realSub hw, ‖headProj (𝕜 := ℂ) D.S x - D.Mv (eigenHeadJac h D.toEigenRaw qbar x) -
      (2 * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)) • D.mv‖ ≤ z₁₁ * ‖x‖) :
    ‖ContinuousLinearMap.fst ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inl ℝ _ ℝ‖ ≤ z₁₁ := by
  have he := single_zero_mem_realSub (p := 2) (M := M) (w := w) hw 1
  have hpos : 0 < ‖(single 0 ((1 : ℝ) : ℂ) : X)‖ := norm_pos_iff.2 (single_ne_zero (by norm_num))
  refine ContinuousLinearMap.opNorm_le_bound _
    (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hE₁₁ _ he)) hpos) fun x => ?_
  rw [fst_comp_inl_apply, ← Submodule.norm_coe]
  refine (congrArg norm ?_).trans_le ((hE₁₁ (x : X) x.2).trans_eq (by rw [Submodule.norm_coe]))
  rw [sub_apply, ContinuousLinearMap.id_apply, Prod.fst_sub, Submodule.coe_sub,
    coe_eigenB0_fst]
  dsimp only
  rw [zero_smul, sub_zero, tailProj_eq_id_sub_headProj, sub_apply,
    ContinuousLinearMap.id_apply]
  abel

/-- The block `(v, λ)` of `id - B₀`: `η ↦ η Mv v̄`. -/
theorem norm_id_sub_eigenB0_fst_inr_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) :
    ‖ContinuousLinearMap.fst ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inr ℝ _ ℝ‖ ≤
      ‖D.Mv (vbar : X)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η => le_of_eq ?_
  rw [fst_comp_inr_apply, ← Submodule.norm_coe, sub_apply,
    ContinuousLinearMap.id_apply, Prod.fst_sub, Submodule.coe_sub, coe_eigenB0_fst]
  dsimp only
  simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, zero_smul, add_zero, zero_sub, neg_neg]
  rw [norm_smul, mul_comm]

/-- The block `(λ, v)` of `id - B₀`: `x ↦ -(b(ψ, eigenHeadJac x) + 2 c b(v̄, P_S x))`, bounded
by `z₂₁` from `hE₂₁`. -/
theorem norm_id_sub_eigenB0_snd_inl_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) {z₂₁ : ℝ}
    (hE₂₁ : ∀ x ∈ realSub hw, |pairing h1 D.ψ (eigenHeadJac h D.toEigenRaw qbar x) +
      2 * D.c * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)| ≤ z₂₁ * ‖x‖) :
    ‖ContinuousLinearMap.snd ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inl ℝ _ ℝ‖ ≤ z₂₁ := by
  have he := single_zero_mem_realSub (p := 2) (M := M) (w := w) hw 1
  have hpos : 0 < ‖(single 0 ((1 : ℝ) : ℂ) : X)‖ := norm_pos_iff.2 (single_ne_zero (by norm_num))
  refine ContinuousLinearMap.opNorm_le_bound _
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hE₂₁ _ he)) hpos) fun x => ?_
  rw [snd_comp_inl_apply, Real.norm_eq_abs, sub_apply, ContinuousLinearMap.id_apply,
    Prod.snd_sub, eigenB0_snd]
  dsimp only
  rw [zero_mul, sub_zero, zero_sub, abs_neg]
  exact (hE₂₁ (x : X) x.2).trans_eq (by rw [Submodule.norm_coe])

/-- The block `(λ, λ)` of `id - B₀`: `η ↦ η (1 + b(ψ, v̄))`. -/
theorem norm_id_sub_eigenB0_snd_inr_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) :
    ‖ContinuousLinearMap.snd ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inr ℝ _ ℝ‖ ≤
      |1 + pairing h1 D.ψ (vbar : X)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun η => le_of_eq ?_
  rw [snd_comp_inr_apply, Real.norm_eq_abs, Real.norm_eq_abs, sub_apply,
    ContinuousLinearMap.id_apply, Prod.snd_sub, eigenB0_snd]
  dsimp only
  simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, add_zero]
  rw [show η - (0 - η * pairing h1 D.ψ (vbar : X)) = (1 + pairing h1 D.ψ (vbar : X)) * η by
    ring, abs_mul]

/-! ### The `λ`-column of `DG(ȳ) - B₀` is zero -/

/-- **The `λ`-column of `DG(ȳ) - B₀` is zero** at a head-supported centre `ȳ = (v̄, lbar)`. -/
theorem quadDeriv_sub_eigenB0_apply_zero_mk (D : EigenData hw) (qbar : X)
    (hqbar : qbar ∈ realSub hw) (vbar : realSub (p := 2) hw)
    (hvS : headProj (𝕜 := ℂ) D.S (vbar : X) = vbar) (η : ℝ) :
    (quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar) -
      eigenB0 hw h1 h D qbar hqbar vbar) (0, η) = 0 := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [coe_quadDeriv_sub_eigenB0_fst hw h1 h D qbar hqbar vbar hvS]
    simp only [ZeroMemClass.coe_zero, map_zero, add_zero, Prod.fst_zero]
  · rw [quadDeriv_sub_eigenB0_snd hw h1 h D qbar hqbar vbar hvS]
    simp only [ZeroMemClass.coe_zero, map_zero, add_zero, Prod.snd_zero]

/-! ### The blocks of `id - DG(ȳ)` at the centre -/

private theorem comp_id_sub_comp {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] G) (Q : H →L[ℝ] E) (B₀ D : E →L[ℝ] E) :
    P ∘L (ContinuousLinearMap.id ℝ E - D) ∘L Q =
      P ∘L (ContinuousLinearMap.id ℝ E - B₀) ∘L Q - P ∘L (D - B₀) ∘L Q := by
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, sub_sub_sub_cancel_right]

/-- The block `(v, v)` of `id - DG(ȳ)`: at most `z₁₁ + Z₁`. -/
theorem norm_id_sub_quadDeriv_fst_inl_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) {z₁₁ Z₁ : ℝ}
    (hE₁₁ : ∀ x ∈ realSub hw, ‖headProj (𝕜 := ℂ) D.S x - D.Mv (eigenHeadJac h D.toEigenRaw qbar x) -
      (2 * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)) • D.mv‖ ≤ z₁₁ * ‖x‖)
    (hZ₁ : ‖eigenB0 hw h1 h D qbar hqbar vbar -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)‖ ≤ Z₁) :
    ‖ContinuousLinearMap.fst ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)) ∘L ContinuousLinearMap.inl ℝ _ ℝ‖ ≤
      z₁₁ + Z₁ := by
  rw [comp_id_sub_comp _ _ (eigenB0 hw h1 h D qbar hqbar vbar)]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_id_sub_eigenB0_fst_inl_le hw h1 h D qbar hqbar vbar hE₁₁)
    ((norm_comp_comp_le _ _ (ContinuousLinearMap.norm_fst_le _ _ _)
      (ContinuousLinearMap.norm_inl_le_one _ _ _) _).trans
        ((norm_sub_rev (quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar))
          (eigenB0 hw h1 h D qbar hqbar vbar)).trans_le hZ₁)))

/-- The block `(v, λ)` of `id - DG(ȳ)`: at most `‖Mv v̄‖`, the `λ`-column of `DG(ȳ) - B₀` being
zero. -/
theorem norm_id_sub_quadDeriv_fst_inr_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) (hvS : headProj (𝕜 := ℂ) D.S (vbar : X) = vbar) :
    ‖ContinuousLinearMap.fst ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)) ∘L ContinuousLinearMap.inr ℝ _ ℝ‖ ≤
      ‖D.Mv (vbar : X)‖ := by
  rw [comp_id_sub_comp _ _ (eigenB0 hw h1 h D qbar hqbar vbar)]
  have h0 : ContinuousLinearMap.fst ℝ _ ℝ ∘L
      (quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar) -
        eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inr ℝ (realSub (p := 2) hw) ℝ = 0 :=
    ContinuousLinearMap.ext fun η =>
      congrArg Prod.fst (quadDeriv_sub_eigenB0_apply_zero_mk hw h1 h D qbar hqbar vbar hvS η)
  rw [h0, sub_zero]
  exact norm_id_sub_eigenB0_fst_inr_le hw h1 h D qbar hqbar vbar

/-- The block `(λ, v)` of `id - DG(ȳ)`: at most `z₂₁ + Z₁`. -/
theorem norm_id_sub_quadDeriv_snd_inl_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) {z₂₁ Z₁ : ℝ}
    (hE₂₁ : ∀ x ∈ realSub hw, |pairing h1 D.ψ (eigenHeadJac h D.toEigenRaw qbar x) +
      2 * D.c * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)| ≤ z₂₁ * ‖x‖)
    (hZ₁ : ‖eigenB0 hw h1 h D qbar hqbar vbar -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)‖ ≤ Z₁) :
    ‖ContinuousLinearMap.snd ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)) ∘L ContinuousLinearMap.inl ℝ _ ℝ‖ ≤
      z₂₁ + Z₁ := by
  rw [comp_id_sub_comp _ _ (eigenB0 hw h1 h D qbar hqbar vbar)]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_id_sub_eigenB0_snd_inl_le hw h1 h D qbar hqbar vbar hE₂₁)
    ((norm_comp_comp_le _ _ (ContinuousLinearMap.norm_snd_le _ _ _)
      (ContinuousLinearMap.norm_inl_le_one _ _ _) _).trans
        ((norm_sub_rev (quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar))
          (eigenB0 hw h1 h D qbar hqbar vbar)).trans_le hZ₁)))

/-- The block `(λ, λ)` of `id - DG(ȳ)`: at most `|1 + b(ψ, v̄)|`. -/
theorem norm_id_sub_quadDeriv_snd_inr_le (D : EigenData hw) (qbar : X) (hqbar : qbar ∈ realSub hw)
    (vbar : realSub (p := 2) hw) (hvS : headProj (𝕜 := ℂ) D.S (vbar : X) = vbar) :
    ‖ContinuousLinearMap.snd ℝ _ ℝ ∘L (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ) -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)) ∘L ContinuousLinearMap.inr ℝ _ ℝ‖ ≤
      |1 + pairing h1 D.ψ (vbar : X)| := by
  rw [comp_id_sub_comp _ _ (eigenB0 hw h1 h D qbar hqbar vbar)]
  have h0 : ContinuousLinearMap.snd ℝ _ ℝ ∘L
      (quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar) -
        eigenB0 hw h1 h D qbar hqbar vbar) ∘L ContinuousLinearMap.inr ℝ (realSub (p := 2) hw) ℝ = 0 :=
    ContinuousLinearMap.ext fun η =>
      congrArg Prod.snd (quadDeriv_sub_eigenB0_apply_zero_mk hw h1 h D qbar hqbar vbar hvS η)
  rw [h0, sub_zero]
  exact norm_id_sub_eigenB0_snd_inr_le hw h1 h D qbar hqbar vbar

/-! ### The bordered eigenpair in a box with two radii -/

/-- The labels of the vector row: `sm` for the slots `(v, v)`, `max(sM, t)` for `(λ, v)`. -/
private theorem norm_label_fst_le (D : EigenData hw) {sM t sm : ℝ} (hMv : ‖D.Mv‖ ≤ sM)
    (ht : ∀ n, ‖tailSymbol (↑D.S : Set M) (fun n => D.μ n - (D.lbar : ℂ)) n‖ ≤ t)
    (hmn : ‖D.mv‖ ≤ sm) (p : Fin 2 × Fin 2 × Fin 2) :
    ‖(blk (prodFamilyCLM (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ))) 0
        (prodTerms (BilG hw h1 D) p).target).compContinuousMultilinearMap
      (prodTerms (BilG hw h1 D) p).B‖ ≤
      if p.2.1 = 0 ∧ p.2.2 = 0 then (if p.1 = 0 then sm else max sM t) else 0 := by
  have hst : 0 ≤ max sM t := (norm_nonneg _).trans (hMv.trans (le_max_left _ _))
  have hsm : 0 ≤ sm := (norm_nonneg _).trans hmn
  obtain ⟨i, j, k⟩ := p
  refine norm_blk_prodFamilyCLM_comp_prodTerm_le _ 0 i j k _ ?_ fun x y => ?_
  · split_ifs <;> first | exact hsm | exact hst | exact le_rfl
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩ <;>
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩ <;>
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩ <;>
  simp only [ContinuousLinearMap.id_apply, prodProj_zero_apply, prodProj_one_apply,
    BilG_apply_zero_mk, Prod.fst_zero, Prod.mk_zero_zero, norm_zero, norm_mk_zero_right,
    one_ne_zero, and_true, and_false, ite_true, ite_false, zero_mul, le_refl]
  · exact (norm_BilG_fst_vec_vec_le hw h1 D hmn _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hsm) (norm_fst_le y) (norm_nonneg _)
      (mul_nonneg hsm (norm_nonneg _)))
  · exact (norm_BilG_fst_scalar_vec_le hw h1 D hMv ht _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (norm_snd_le x)) hst)
      (norm_fst_le y) (norm_nonneg _) (mul_nonneg hst (norm_nonneg _)))

/-- The labels of the scalar row: `|c|` for the slots `(v, v)`, `sψ` for `(λ, v)`. -/
private theorem norm_label_snd_le (D : EigenData hw) {sψ : ℝ} (hψn : ‖D.ψ‖ ≤ sψ)
    (p : Fin 2 × Fin 2 × Fin 2) :
    ‖(blk (prodFamilyCLM (ContinuousLinearMap.id ℝ (realSub (p := 2) hw × ℝ))) 1
        (prodTerms (BilG hw h1 D) p).target).compContinuousMultilinearMap
      (prodTerms (BilG hw h1 D) p).B‖ ≤
      if p.2.1 = 0 ∧ p.2.2 = 1 then (if p.1 = 0 then |D.c| else sψ) else 0 := by
  have hsψ : 0 ≤ sψ := (norm_nonneg _).trans hψn
  obtain ⟨i, j, k⟩ := p
  refine norm_blk_prodFamilyCLM_comp_prodTerm_le _ 1 i j k _ ?_ fun x y => ?_
  · split_ifs <;> first | exact abs_nonneg _ | exact hsψ | exact le_rfl
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩ <;>
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩ <;>
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩ <;>
  simp only [ContinuousLinearMap.id_apply, prodProj_zero_apply, prodProj_one_apply,
    BilG_apply_zero_mk, Prod.snd_zero, Prod.mk_zero_zero, norm_zero, norm_mk_zero_left,
    one_ne_zero, zero_ne_one, and_true, and_false, ite_true, ite_false, zero_mul, le_refl,
    Real.norm_eq_abs]
  · exact (abs_BilG_snd_vec_vec_le hw h1 D _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _)) (norm_fst_le y) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  · exact (abs_BilG_snd_scalar_vec_le hw h1 D hψn _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (norm_snd_le x)) hsψ)
      (norm_fst_le y) (norm_nonneg _) (mul_nonneg hsψ (norm_nonneg _)))

/-- The sums of labels times majorant variations: the vector row. -/
private theorem sum_label_fst {sM t sm rv rl : ℝ} (j : Fin 2) :
    ∑ p : Fin 2 × Fin 2 × Fin 2,
      (if p.2.1 = 0 ∧ p.2.2 = 0 then (if p.1 = 0 then sm else max sM t) else 0) *
        ((if p.1 = j then ![rv, rl] p.2.1 else 0) + (if p.2.1 = j then ![rv, rl] p.1 else 0)) =
      ![max sM t * rl + 2 * sm * rv, max sM t * rv] j := by
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, and_true, and_false, ite_true, ite_false, zero_mul,
      add_zero, zero_add]
    ring
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, zero_ne_one, and_true, and_false, ite_true, ite_false, mul_zero, zero_mul,
      add_zero, zero_add]

/-- The sums of labels times majorant variations: the scalar row. -/
private theorem sum_label_snd {c sψ rv rl : ℝ} (j : Fin 2) :
    ∑ p : Fin 2 × Fin 2 × Fin 2,
      (if p.2.1 = 0 ∧ p.2.2 = 1 then (if p.1 = 0 then c else sψ) else 0) *
        ((if p.1 = j then ![rv, rl] p.2.1 else 0) + (if p.2.1 = j then ![rv, rl] p.1 else 0)) =
      ![sψ * rl + 2 * c * rv, sψ * rv] j := by
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, zero_ne_one, and_true, and_false, ite_true, ite_false, zero_mul,
      add_zero, zero_add]
    ring
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, zero_ne_one, and_true, and_false, ite_true, ite_false, mul_zero, zero_mul,
      add_zero, zero_add]

/-- The sums of labels times remainder majorants: the vector row. -/
private theorem sum_label_fst_remainder {sM t sm rv rl : ℝ} :
    ∑ p : Fin 2 × Fin 2 × Fin 2,
      (if p.2.1 = 0 ∧ p.2.2 = 0 then (if p.1 = 0 then sm else max sM t) else 0) *
        (![rv, rl] p.1 * ![rv, rl] p.2.1) = (max sM t * rl + sm * rv) * rv := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, and_true, and_false, ite_true, ite_false, zero_mul, add_zero]
  ring

/-- The sums of labels times remainder majorants: the scalar row. -/
private theorem sum_label_snd_remainder {c sψ rv rl : ℝ} :
    ∑ p : Fin 2 × Fin 2 × Fin 2,
      (if p.2.1 = 0 ∧ p.2.2 = 1 then (if p.1 = 0 then c else sψ) else 0) *
        (![rv, rl] p.1 * ![rv, rl] p.2.1) = (sψ * rl + c * rv) * rv := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, zero_ne_one, and_true, and_false, ite_true, ite_false, zero_mul, add_zero,
    zero_add]
  ring

/-- **The eigenpair in a box, remainder form.** In the box `‖v - v̄‖ ≤ rv`, `|λ - lbar| ≤ rl`
about the centre `(v̄, lbar)`, `G = eigenMap` has exactly one zero under two invariance rows and two
contraction rows at a weight `(ηv, ηl)` with `ηv, ηl > 0`. The invariance rows bound the value of
the bilinear part at the increments: `y₁ + (z₁₁ + Z₁) rv + e₁₂ rl + (max(sM, t) rl + sm rv) rv ≤ rv`
and `y₂ + (z₂₁ + Z₁) rv + e₂₂ rl + (sψ rl + |c| rv) rv ≤ rl`, half of the second-order part of the
rows `y + K r ≤ r`. The contraction rows are `K η < η` for the block matrix `K` of
`existsUnique_eigenMap_eq_zero_box`. -/
theorem existsUnique_eigenMap_eq_zero_box_remainder (D : EigenData hw) (qbar : X)
    (hqbar : qbar ∈ realSub hw) (vbar : realSub (p := 2) hw)
    (hvS : headProj (𝕜 := ℂ) D.S (vbar : X) = vbar)
    {y₁ y₂ z₁₁ z₂₁ e₁₂ e₂₂ Z₁ sM t sm sψ rv rl ηv ηl : ℝ} (hrv : 0 ≤ rv) (hrl : 0 ≤ rl)
    (hy₁ : ‖(eigenMap hw h1 h D (vbar, D.lbar)).1‖ ≤ y₁)
    (hy₂ : |(eigenMap hw h1 h D (vbar, D.lbar)).2| ≤ y₂)
    (hE₁₁ : ∀ x ∈ realSub hw, ‖headProj (𝕜 := ℂ) D.S x - D.Mv (eigenHeadJac h D.toEigenRaw qbar x) -
      (2 * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)) • D.mv‖ ≤ z₁₁ * ‖x‖)
    (hMvv : ‖D.Mv (vbar : X)‖ ≤ e₁₂)
    (hE₂₁ : ∀ x ∈ realSub hw, |pairing h1 D.ψ (eigenHeadJac h D.toEigenRaw qbar x) +
      2 * D.c * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)| ≤ z₂₁ * ‖x‖)
    (hess : |1 + pairing h1 D.ψ (vbar : X)| ≤ e₂₂)
    (hZ₁ : ‖eigenB0 hw h1 h D qbar hqbar vbar -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)‖ ≤ Z₁)
    (hMv : ‖D.Mv‖ ≤ sM)
    (ht : ∀ n, ‖tailSymbol (↑D.S : Set M) (fun n => D.μ n - (D.lbar : ℂ)) n‖ ≤ t)
    (hmn : ‖D.mv‖ ≤ sm) (hψn : ‖D.ψ‖ ≤ sψ)
    (hinv₁ : y₁ + ((z₁₁ + Z₁) * rv + e₁₂ * rl) + (max sM t * rl + sm * rv) * rv ≤ rv)
    (hinv₂ : y₂ + ((z₂₁ + Z₁) * rv + e₂₂ * rl) + (sψ * rl + |D.c| * rv) * rv ≤ rl)
    (hηv : 0 < ηv) (hηl : 0 < ηl)
    (hcon₁ : (z₁₁ + Z₁ + (max sM t * rl + 2 * sm * rv)) * ηv + (e₁₂ + max sM t * rv) * ηl < ηv)
    (hcon₂ : (z₂₁ + Z₁ + (sψ * rl + 2 * |D.c| * rv)) * ηv + (e₂₂ + sψ * rv) * ηl < ηl) :
    ∃! y, y ∈ Metric.closedBall vbar rv ×ˢ Metric.closedBall D.lbar rl ∧
      eigenMap hw h1 h D y = 0 := by
  have hK : ∀ (e : ℝ) {ℓ : Fin 2 × Fin 2 × Fin 2 → ℝ} {s : ℝ} (j : Fin 2),
      ∑ p, ℓ p * ((if p.1 = j then ![rv, rl] p.2.1 else 0) +
        (if p.2.1 = j then ![rv, rl] p.1 else 0)) = s →
      e + ∑ p, ℓ p * ((prodTerms (BilG hw h1 D) p).dmaj (![‖vbar‖, ‖D.lbar‖] + ![rv, rl]) j -
        (prodTerms (BilG hw h1 D) p).dmaj ![‖vbar‖, ‖D.lbar‖] j) ≤ e + s := fun e ℓ s j hs =>
    le_of_eq (congrArg (e + ·) ((Finset.sum_congr rfl fun p _ =>
      congrArg (ℓ p * ·) (dmaj_add_sub_dmaj_prodTerm p.1 p.2.1 p.2.2 _ _ _ j)).trans hs))
  have hR : ∀ (y e : ℝ) {ℓ : Fin 2 × Fin 2 × Fin 2 → ℝ} {s : ℝ},
      ∑ p, ℓ p * (![rv, rl] p.1 * ![rv, rl] p.2.1) = s →
      y + e + ∑ p, ℓ p * ((prodTerms (BilG hw h1 D) p).maj (![‖vbar‖, ‖D.lbar‖] + ![rv, rl]) -
        (prodTerms (BilG hw h1 D) p).maj ![‖vbar‖, ‖D.lbar‖] -
        ∑ j, (prodTerms (BilG hw h1 D) p).dmaj ![‖vbar‖, ‖D.lbar‖] j * ![rv, rl] j) =
        y + e + s := fun y e ℓ s hs =>
    congrArg (y + e + ·) ((Finset.sum_congr rfl fun p _ =>
      congrArg (ℓ p * ·) (maj_add_sub_sub_prodTerm p.1 p.2.1 p.2.2 _ _ _)).trans hs)
  rw [eigenMap_eq_quadMap, ← prodPolyMap_prodTerms]
  exact box_zero_of_prodPoly_remainder (A := ContinuousLinearMap.id ℝ _) (a := (vbar, D.lbar))
    (ρ₁ := ‖vbar‖) (ρ₂ := ‖D.lbar‖) (y₁ := y₁) (y₂ := y₂)
    (e₁₁ := z₁₁ + Z₁) (e₁₂ := e₁₂) (e₂₁ := z₂₁ + Z₁) (e₂₂ := e₂₂)
    (K₁₁ := z₁₁ + Z₁ + (max sM t * rl + 2 * sm * rv)) (K₁₂ := e₁₂ + max sM t * rv)
    (K₂₁ := z₂₁ + Z₁ + (sψ * rl + 2 * |D.c| * rv)) (K₂₂ := e₂₂ + sψ * rv) hrv hrl
    (fun _ _ hxy => hxy) le_rfl le_rfl
    (by rw [ContinuousLinearMap.id_apply, prodPolyMap_prodTerms, ← eigenMap_eq_quadMap]
        exact hy₁)
    (by rw [ContinuousLinearMap.id_apply, prodPolyMap_prodTerms, ← eigenMap_eq_quadMap,
          Real.norm_eq_abs]
        exact hy₂)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact norm_id_sub_quadDeriv_fst_inl_le hw h1 h D qbar hqbar vbar hE₁₁ hZ₁)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact (norm_id_sub_quadDeriv_fst_inr_le hw h1 h D qbar hqbar vbar hvS).trans hMvv)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact norm_id_sub_quadDeriv_snd_inl_le hw h1 h D qbar hqbar vbar hE₂₁ hZ₁)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact (norm_id_sub_quadDeriv_snd_inr_le hw h1 h D qbar hqbar vbar hvS).trans hess)
    (fun p _ => norm_label_fst_le hw h1 D hMv ht hmn p)
    (fun p _ => norm_label_snd_le hw h1 D hψn p)
    ((hR _ _ sum_label_fst_remainder).trans_le hinv₁)
    ((hR _ _ sum_label_snd_remainder).trans_le hinv₂)
    (hK _ 0 (sum_label_fst 0)) (hK _ 1 (sum_label_fst 1))
    (hK _ 0 (sum_label_snd 0)) (hK _ 1 (sum_label_snd 1))
    hηv hηl hcon₁ hcon₂

/-- **The eigenpair in a box.** In the box `‖v - v̄‖ ≤ rv`, `|λ - lbar| ≤ rl` about the centre
`(v̄, lbar)`, `G = eigenMap` has exactly one zero under the two row inequalities of the block
matrix `K` of `id - DG`: `K₁₁ = z₁₁ + Z₁ + max(sM, t) rl + 2 sm rv`, `K₁₂ = e₁₂ + max(sM, t) rv`,
`K₂₁ = z₂₁ + Z₁ + sψ rl + 2 |c| rv`, `K₂₂ = e₂₂ + sψ rv`. The central blocks come from the `Z₀`
hypotheses (`hE₁₁`, `hMvv`, `hE₂₁`, `hess`) and from `Z₁`, which does not enter the `λ`-column;
the variation is counted slot by slot on the eight terms of `Bil_G` (`prodTerms`), the term
`λ v` with one slot in each component, and enters through the derivative form `box_zero_of_prodPoly`
of the box theorem with the preconditioner `id`. -/
theorem existsUnique_eigenMap_eq_zero_box (D : EigenData hw) (qbar : X)
    (hqbar : qbar ∈ realSub hw) (vbar : realSub (p := 2) hw)
    (hvS : headProj (𝕜 := ℂ) D.S (vbar : X) = vbar)
    {y₁ y₂ z₁₁ z₂₁ e₁₂ e₂₂ Z₁ sM t sm sψ rv rl : ℝ} (hrv : 0 ≤ rv) (hrl : 0 ≤ rl)
    (hy₁ : ‖(eigenMap hw h1 h D (vbar, D.lbar)).1‖ ≤ y₁)
    (hy₂ : |(eigenMap hw h1 h D (vbar, D.lbar)).2| ≤ y₂)
    (hE₁₁ : ∀ x ∈ realSub hw, ‖headProj (𝕜 := ℂ) D.S x - D.Mv (eigenHeadJac h D.toEigenRaw qbar x) -
      (2 * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)) • D.mv‖ ≤ z₁₁ * ‖x‖)
    (hMvv : ‖D.Mv (vbar : X)‖ ≤ e₁₂)
    (hE₂₁ : ∀ x ∈ realSub hw, |pairing h1 D.ψ (eigenHeadJac h D.toEigenRaw qbar x) +
      2 * D.c * pairing h1 (vbar : X) (headProj (𝕜 := ℂ) D.S x)| ≤ z₂₁ * ‖x‖)
    (hess : |1 + pairing h1 D.ψ (vbar : X)| ≤ e₂₂)
    (hZ₁ : ‖eigenB0 hw h1 h D qbar hqbar vbar -
      quadDeriv (LG hw h1 h D) (BilG hw h1 D) (vbar, D.lbar)‖ ≤ Z₁)
    (hMv : ‖D.Mv‖ ≤ sM)
    (ht : ∀ n, ‖tailSymbol (↑D.S : Set M) (fun n => D.μ n - (D.lbar : ℂ)) n‖ ≤ t)
    (hmn : ‖D.mv‖ ≤ sm) (hψn : ‖D.ψ‖ ≤ sψ)
    (hinv₁ : y₁ + ((z₁₁ + Z₁ + (max sM t * rl + 2 * sm * rv)) * rv +
      (e₁₂ + max sM t * rv) * rl) ≤ rv)
    (hinv₂ : y₂ + ((z₂₁ + Z₁ + (sψ * rl + 2 * |D.c| * rv)) * rv + (e₂₂ + sψ * rv) * rl) ≤ rl)
    (hcon₁ : (z₁₁ + Z₁ + (max sM t * rl + 2 * sm * rv)) * rv + (e₁₂ + max sM t * rv) * rl < rv)
    (hcon₂ : (z₂₁ + Z₁ + (sψ * rl + 2 * |D.c| * rv)) * rv + (e₂₂ + sψ * rv) * rl < rl) :
    ∃! y, y ∈ Metric.closedBall vbar rv ×ˢ Metric.closedBall D.lbar rl ∧
      eigenMap hw h1 h D y = 0 := by
  have hK : ∀ (e : ℝ) {ℓ : Fin 2 × Fin 2 × Fin 2 → ℝ} {s : ℝ} (j : Fin 2),
      ∑ p, ℓ p * ((if p.1 = j then ![rv, rl] p.2.1 else 0) +
        (if p.2.1 = j then ![rv, rl] p.1 else 0)) = s →
      e + ∑ p, ℓ p * ((prodTerms (BilG hw h1 D) p).dmaj (![‖vbar‖, ‖D.lbar‖] + ![rv, rl]) j -
        (prodTerms (BilG hw h1 D) p).dmaj ![‖vbar‖, ‖D.lbar‖] j) ≤ e + s := fun e ℓ s j hs =>
    le_of_eq (congrArg (e + ·) ((Finset.sum_congr rfl fun p _ =>
      congrArg (ℓ p * ·) (dmaj_add_sub_dmaj_prodTerm p.1 p.2.1 p.2.2 _ _ _ j)).trans hs))
  rw [eigenMap_eq_quadMap, ← prodPolyMap_prodTerms]
  exact box_zero_of_prodPoly (A := ContinuousLinearMap.id ℝ _) (a := (vbar, D.lbar))
    (ρ₁ := ‖vbar‖) (ρ₂ := ‖D.lbar‖) (y₁ := y₁) (y₂ := y₂)
    (e₁₁ := z₁₁ + Z₁) (e₁₂ := e₁₂) (e₂₁ := z₂₁ + Z₁) (e₂₂ := e₂₂)
    (K₁₁ := z₁₁ + Z₁ + (max sM t * rl + 2 * sm * rv)) (K₁₂ := e₁₂ + max sM t * rv)
    (K₂₁ := z₂₁ + Z₁ + (sψ * rl + 2 * |D.c| * rv)) (K₂₂ := e₂₂ + sψ * rv) hrv hrl
    (fun _ _ hxy => hxy) le_rfl le_rfl
    (by rw [ContinuousLinearMap.id_apply, prodPolyMap_prodTerms, ← eigenMap_eq_quadMap]
        exact hy₁)
    (by rw [ContinuousLinearMap.id_apply, prodPolyMap_prodTerms, ← eigenMap_eq_quadMap,
          Real.norm_eq_abs]
        exact hy₂)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact norm_id_sub_quadDeriv_fst_inl_le hw h1 h D qbar hqbar vbar hE₁₁ hZ₁)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact (norm_id_sub_quadDeriv_fst_inr_le hw h1 h D qbar hqbar vbar hvS).trans hMvv)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact norm_id_sub_quadDeriv_snd_inl_le hw h1 h D qbar hqbar vbar hE₂₁ hZ₁)
    (by rw [prodPolyDeriv_prodTerms, ContinuousLinearMap.id_comp]
        exact (norm_id_sub_quadDeriv_snd_inr_le hw h1 h D qbar hqbar vbar hvS).trans hess)
    (fun p _ => norm_label_fst_le hw h1 D hMv ht hmn p)
    (fun p _ => norm_label_snd_le hw h1 D hψn p)
    (hK _ 0 (sum_label_fst 0)) (hK _ 1 (sum_label_fst 1))
    (hK _ 0 (sum_label_snd 0)) (hK _ 1 (sum_label_snd 1))
    hinv₁ hinv₂ hcon₁ hcon₂

/-- **The raw equations in a set.** Under tail nonresonance, the head support of `mv` and bordered
head injectivity, exactly one zero of `G` in a set `s` is exactly one solution of (E1)
`μₙvₙ + (q ⋆ v)ₙ − λvₙ = 0` and (E2) `pairing v v = 1` in `s`. -/
theorem existsUnique_eigen_of_existsUnique_eigenMap_eq_zero (D : EigenData hw)
    (hres : ∀ n ∉ D.S, D.μ n ≠ (D.lbar : ℂ)) (hmvS : headProj (𝕜 := ℂ) D.S D.mv = D.mv)
    (hinj : borderInj hw h1 D) {s : Set (realSub (p := 2) hw × ℝ)}
    (h0 : ∃! y, y ∈ s ∧ eigenMap hw h1 h D y = 0) :
    ∃! y, y ∈ s ∧ ((∀ n, D.μ n * coeff (y.1 : X) n + coeff (convCLM h D.q (y.1 : X)) n -
      (y.2 : ℂ) * coeff (y.1 : X) n = 0) ∧ pairing h1 (y.1 : X) (y.1 : X) = 1) := by
  simpa only [eigenMap_eq_zero_iff hw h1 h D hres hmvS hinj] using h0

end Family

end RadiiPolynomial.Fourier.Eigenpair
