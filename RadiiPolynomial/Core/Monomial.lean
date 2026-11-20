import RadiiPolynomial.Core.Theorem
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Monomial maps of degree `d` and their radii theorem

For `f x = c + L x + B (x, …, x)`, the map `B : E [×d]→L[𝕜] F` is a continuous `d`-linear map,
not assumed symmetric. Its derivative at `x` is `L` plus the sum over the slots `i` of the linear
map `h ↦ B (x, …, h, …, x)`.

The variation of the derivative is bounded without division: for `‖x‖ ≤ a` and `‖y‖ ≤ b`,
`‖Df x - Df y‖ ≤ d ‖B‖ ‖x - y‖ H_{d-1}(a, b)`, where `H_0 = 0` and
`H_{j+1}(a, b) = a ^ j + b H_j(a, b)`, so that `(a - b) H_j(a, b) = a ^ j - b ^ j`.
On a closed ball of radius `r` about a centre of norm at most `ρ`, this gives the curvature bound
`Z₂(r) = d K H_{d-1}(ρ + r, ρ)` for `‖A ∘ B‖ ≤ K`; at `d = 3` it is `3 K (2ρ + r)`.

Calculus uses normed spaces only. The radii theorem adds completeness of the domain and explicit
real scalar structures, as for quadratic maps.
-/

noncomputable section

namespace RadiiPolynomial

open ContinuousLinearMap Metric

/-! ## The divided difference of a power -/

section PowDivDiff

variable {R : Type*}

/-- The divided difference of `t ↦ t ^ j` at `a` and `b`, written without division:
`powDivDiff a b j = ∑ i < j, a ^ i b ^ (j - 1 - i)`. -/
def powDivDiff [Semiring R] (a b : R) : ℕ → R
  | 0 => 0
  | j + 1 => a ^ j + b * powDivDiff a b j

@[simp] theorem powDivDiff_zero [Semiring R] (a b : R) : powDivDiff a b 0 = 0 := rfl

theorem powDivDiff_succ [Semiring R] (a b : R) (j : ℕ) :
    powDivDiff a b (j + 1) = a ^ j + b * powDivDiff a b j := rfl

theorem powDivDiff_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 ≤ powDivDiff a b j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg (pow_nonneg ha j) (mul_nonneg hb ih)

end PowDivDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {d : ℕ}

/-! ## The map and its derivative -/

/-- An affine map plus a continuous `d`-linear map evaluated on the diagonal. -/
def monomialMap (c : F) (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F) (x : E) : F :=
  c + L x + B (fun _ => x)

/-- The derivative expression retains every slot of the multilinear map. -/
abbrev monomialDeriv (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F) (x : E) : E →L[𝕜] F :=
  L + ∑ i, B.toContinuousLinearMap (fun _ => x) i

/-- The derivative of a monomial map, without completeness or symmetry assumptions. -/
theorem hasFDerivAt_monomialMap (c : F) (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F) (x : E) :
    HasFDerivAt (monomialMap c L B) (monomialDeriv L B x) x := by
  have hB := (B.hasFDerivAt (fun _ => x)).comp x
    (ContinuousLinearMap.pi fun _ : Fin d => ContinuousLinearMap.id 𝕜 E).hasFDerivAt
  have hD : (B.linearDeriv fun _ => x).comp
      (ContinuousLinearMap.pi fun _ : Fin d => ContinuousLinearMap.id 𝕜 E) =
      ∑ i, B.toContinuousLinearMap (fun _ => x) i := by
    ext h
    simp only [comp_apply, ContinuousMultilinearMap.linearDeriv_apply, pi_apply, id_apply,
      sum_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have h := ((hasFDerivAt_const c x).add L.hasFDerivAt).add (hB.congr_fderiv hD)
  change HasFDerivAt (monomialMap c L B) ((0 + L) + ∑ i, B.toContinuousLinearMap (fun _ => x) i)
    x at h
  simpa only [monomialDeriv, zero_add] using h

/-- Composition on the output side commutes with the derivative expression. -/
theorem comp_monomialDeriv (A : F →L[𝕜] G) (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F) (x : E) :
    A.comp (monomialDeriv L B x) =
      monomialDeriv (A.comp L) (A.compContinuousMultilinearMap B) x := by
  ext h
  simp only [monomialDeriv, comp_apply, add_apply, sum_apply, map_add, map_sum,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-! ## The variation of the derivative -/

/-- The variation of a multilinear map along the diagonal, by peeling off the first slot. -/
theorem norm_apply_diag_sub_le {n : ℕ} (C : E [×n]→L[𝕜] F) {a b : ℝ} {x y : E}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖C (fun _ => x) - C (fun _ => y)‖ ≤ ‖C‖ * ‖x - y‖ * powDivDiff a b n := by
  have ha := (norm_nonneg x).trans hx
  have hb := (norm_nonneg y).trans hy
  induction n with
  | zero =>
    rw [Subsingleton.elim (fun _ : Fin 0 => x) fun _ => y, sub_self, norm_zero, powDivDiff_zero,
      mul_zero]
  | succ n ih =>
    have hcons (t : E) : (Fin.cons t fun _ : Fin n => t : Fin (n + 1) → E) = fun _ => t :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hc (t : E) : ‖C.curryLeft t‖ ≤ ‖C‖ * ‖t‖ := by
      simpa only [ContinuousMultilinearMap.curryLeft_norm] using C.curryLeft.le_opNorm t
    have hsplit : C (fun _ => x) - C (fun _ => y) =
        C.curryLeft (x - y) (fun _ => x) +
          (C.curryLeft y (fun _ => x) - C.curryLeft y (fun _ => y)) := by
      simp only [map_sub, sub_apply, ContinuousMultilinearMap.curryLeft_apply, hcons]
      abel
    have h₁ : ‖C.curryLeft (x - y) (fun _ => x)‖ ≤ ‖C‖ * ‖x - y‖ * a ^ n := by
      refine ((C.curryLeft (x - y)).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hc _) (pow_le_pow_left₀ (norm_nonneg x) hx n) (by positivity)
        (by positivity)
    have h₂ : ‖C.curryLeft y (fun _ => x) - C.curryLeft y (fun _ => y)‖ ≤
        ‖C‖ * b * ‖x - y‖ * powDivDiff a b n :=
      (ih (C.curryLeft y)).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hc y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
          (norm_nonneg _)) (powDivDiff_nonneg ha hb n)
    rw [hsplit, powDivDiff_succ]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

/-- Moving a slot to the last position presents its partial map as a right curry. -/
private theorem curryRight_domDomCongr_swap {n : ℕ} (B : E [×n + 1]→L[𝕜] F) (i : Fin (n + 1))
    (x : E) :
    (B.domDomCongr (Equiv.swap i (Fin.last n))).curryRight (fun _ => x) =
      B.toContinuousLinearMap (fun _ => x) i := by
  ext h
  rw [ContinuousMultilinearMap.curryRight_apply, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hj : Equiv.swap i (Fin.last n) j ≠ Fin.last n := by
      simpa only [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] using hji
    obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [Function.update_of_ne hji, ← hk, Fin.snoc_castSucc]

/-- The variation of the derivative of the diagonal part, slot by slot, without symmetry. -/
theorem norm_monomialDeriv_sub_le (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F) {a b : ℝ} {x y : E}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖monomialDeriv L B x - monomialDeriv L B y‖ ≤ d * ‖B‖ * ‖x - y‖ * powDivDiff a b (d - 1) := by
  rw [monomialDeriv, monomialDeriv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  cases d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_mul,
      le_refl]
  | succ n =>
    refine (Finset.sum_le_sum fun i _ =>
      (show _ ≤ ‖B‖ * ‖x - y‖ * powDivDiff a b n from ?_)).trans_eq ?_
    · rw [← curryRight_domDomCongr_swap, ← curryRight_domDomCongr_swap]
      simpa only [ContinuousMultilinearMap.curryRight_norm,
        ContinuousMultilinearMap.norm_domDomCongr] using
        norm_apply_diag_sub_le (B.domDomCongr (Equiv.swap i (Fin.last n))).curryRight hx hy
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.add_sub_cancel]
      ring

/-- A curvature bound for a monomial map, before restricting to a ball: the constant is the norm
of the preconditioned multilinear map. -/
theorem norm_comp_monomialDeriv_sub_le (A : F →L[𝕜] G) (L : E →L[𝕜] F) (B : E [×d]→L[𝕜] F)
    {a b : ℝ} {y x : E} (hy : ‖y‖ ≤ a) (hx : ‖x‖ ≤ b) :
    ‖A.comp (monomialDeriv L B y - monomialDeriv L B x)‖ ≤
      d * ‖A.compContinuousMultilinearMap B‖ * ‖y - x‖ * powDivDiff a b (d - 1) := by
  rw [ContinuousLinearMap.comp_sub, comp_monomialDeriv, comp_monomialDeriv]
  exact norm_monomialDeriv_sub_le _ _ hy hx

/-- The ball form of the curvature bound: centre of norm at most `ρ`, every point of the closed
ball of radius `r`. -/
theorem norm_comp_monomialDeriv_sub_le_of_mem_closedBall (A : F →L[𝕜] G) (L : E →L[𝕜] F)
    (B : E [×d]→L[𝕜] F) {K ρ r : ℝ} {xBar y : E}
    (hK : ‖A.compContinuousMultilinearMap B‖ ≤ K) (hρ : ‖xBar‖ ≤ ρ)
    (hy : y ∈ closedBall xBar r) :
    ‖A.comp (monomialDeriv L B y - monomialDeriv L B xBar)‖ ≤
      (d * K * powDivDiff (ρ + r) ρ (d - 1)) * r := by
  rw [mem_closedBall, dist_eq_norm] at hy
  have hya : ‖y‖ ≤ ρ + r := by
    linarith [norm_le_insert' y xBar]
  have hH := powDivDiff_nonneg ((norm_nonneg y).trans hya) ((norm_nonneg xBar).trans hρ) (d - 1)
  refine (norm_comp_monomialDeriv_sub_le A L B hya hρ).trans
    (le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ hH) (mul_right_comm _ r _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)) hy (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg d) ((norm_nonneg _).trans hK))

/-! ## The radii theorem -/

section Radii

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace E]

/-- Monomial radii theorem with an open-ball zero and invertible real derivative.
The curvature bound is the polynomial `r ↦ d K H_{d-1}(ρ + r, ρ)`, with `K` a bound of the
preconditioned multilinear map and `ρ` a bound of the centre. -/
theorem monomial_radii_theorem_nondegenerate_local
    {c : F} {L : E →L[𝕜] F} {B : E [×d]→L[𝕜] F}
    {xBar : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Y₀ Z₀ Z₁ K ρ r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖A (monomialMap c L B xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - monomialDeriv L B xBar)‖ ≤ Z₁)
    (hK : ‖A.compContinuousMultilinearMap B‖ ≤ K)
    (hρ : ‖xBar‖ ≤ ρ)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun r => d * K * powDivDiff (ρ + r) ρ (d - 1)) r₀ < 0)
    (hA : Function.Injective A) :
    ∃ xTilde ∈ ball xBar r₀, monomialMap c L B xTilde = 0 ∧
      ((monomialDeriv L B xTilde).restrictScalars ℝ).IsInvertible ∧
      ∀ z ∈ closedBall xBar r₀, monomialMap c L B z = 0 → z = xTilde := by
  refine general_radii_polynomial_theorem_nondegenerate_local
    (f := monomialMap c L B) (Df := fun x => (monomialDeriv L B x).restrictScalars ℝ)
    (A := A.restrictScalars ℝ) (A_dagger := A_dagger.restrictScalars ℝ)
    hr₀ hY₀ ?_ ?_ ?_ (fun x _ =>
      ((hasFDerivAt_monomialMap c L B x).restrictScalars ℝ).hasFDerivWithinAt) hrad hA
  · change ‖(ContinuousLinearMap.id 𝕜 E - A.comp A_dagger).restrictScalars ℝ‖ ≤ Z₀
    rwa [ContinuousLinearMap.norm_restrictScalars]
  · change ‖(A.comp (A_dagger - monomialDeriv L B xBar)).restrictScalars ℝ‖ ≤ Z₁
    rwa [ContinuousLinearMap.norm_restrictScalars]
  · intro y hy
    change ‖(A.comp (monomialDeriv L B y - monomialDeriv L B xBar)).restrictScalars ℝ‖ ≤
      (d * K * powDivDiff (ρ + r₀) ρ (d - 1)) * r₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_comp_monomialDeriv_sub_le_of_mem_closedBall A L B hK hρ hy

/-- A unique closed-ball zero from the monomial radii bounds. -/
theorem monomial_radii_theorem_local
    {c : F} {L : E →L[𝕜] F} {B : E [×d]→L[𝕜] F}
    {xBar : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Y₀ Z₀ Z₁ K ρ r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖A (monomialMap c L B xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - monomialDeriv L B xBar)‖ ≤ Z₁)
    (hK : ‖A.compContinuousMultilinearMap B‖ ≤ K)
    (hρ : ‖xBar‖ ≤ ρ)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun r => d * K * powDivDiff (ρ + r) ρ (d - 1)) r₀ < 0)
    (hA : Function.Injective A) :
    ∃! xTilde ∈ closedBall xBar r₀, monomialMap c L B xTilde = 0 := by
  obtain ⟨x, hx, hfx, -, hu⟩ :=
    monomial_radii_theorem_nondegenerate_local hr₀ hY₀ hZ₀ hZ₁ hK hρ hrad hA
  exact ⟨x, ⟨ball_subset_closedBall hx, hfx⟩, fun z ⟨hz, hz0⟩ => hu z hz hz0⟩

end Radii

end RadiiPolynomial
