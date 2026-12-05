import RadiiPolynomial.Applications.IVP.Taylor.Polynomial
import RadiiPolynomial.Certification.Rational.Matrix
import RadiiPolynomial.Certification.IVP.HeadData
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Omega
import RadiiPolynomial.Certification.Witness
import RadiiPolynomial.Certification.RadiiPolynomialQ
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Compatibility.TaylorTailL1

/-!
# Taylor certification adapter

Exact rational centre, derivative and tail checks for polynomial Taylor IVPs.
The finite inputs and finite-defect check are shared with Chebyshev IVPs;
these clauses account for the Taylor residual and tail geometry.
-/

open scoped BigOperators Topology
open RadiiPolynomial MvPolyBridge RadiiPolynomial.Certification.Rational
open RadiiPolynomial.WeightedLp
open Finset

namespace IVP

/-! ## Computable ℚ quantities of the stored data and the syntax -/

section TaylorQ

variable {ν : PosReal} {L N : ℕ} [NeZero L]

/-- Exact ℚ weighted norm of the stored approximate solution, per component. -/
def abarNormQ (N : ℕ) (abar_Q : Fin L → Array ℚ) (ν_q : ℚ) (i : Fin L) : ℚ :=
  ∑ k ∈ Finset.Icc 0 N, |(abar_Q i).getD k 0| * ν_q ^ k



/-- Syntactic derivative-Lipschitz constant `max_l derivativeLipschitzBound (f_l) S` at the
radii `S`. -/
def DLipBoundQ (f_cpoly : Fin L → CompPoly L) (S : Fin L → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun l => (f_cpoly l).derivativeLipschitzBound S

/-- Components with a nonzero syntactic derivative-Lipschitz constant at the radii `S`
(computed from the syntax). A component outside the set has syntactic constant `0` at every
nonnegative radii below `S` (monotonicity; used in `TaylorData.Z₂_le_of_Q`); a component inside
it need not have a moving derivative, since the syntax can contain cancelling terms. -/
def activeQ (f_cpoly : Fin L → CompPoly L) (S : Fin L → ℚ) : Finset (Fin L) :=
  Finset.univ.filter fun l => (f_cpoly l).derivativeLipschitzBound S ≠ 0

/-- Coefficient array of `p` evaluated at `ā` over its syntactic support window. -/
def evalArr (N : ℕ) (abar_Q : Fin L → Array ℚ) (p : CompPoly L) : Array ℚ :=
  Array.mk ((List.range (CompPoly.supportBound N p + 1)).map fun k => p.evalCoeff abar_Q k)

/-- The rational head-column maximum of the tail kernel of `p(ā)`: `colMax q N d` with
`q k = |p(ā)_k| ν_q^(k+1)` and `d = CompPoly.supportBound N p`. -/
def kerColMaxQ (N : ℕ) (abar_Q : Fin L → Array ℚ) (ν_q : ℚ) (p : CompPoly L) : ℚ :=
  colMax (fun k => |(evalArr N abar_Q p).getD k 0| * ν_q ^ (k + 1)) N (CompPoly.supportBound N p)


/-- Support index of `F(ā)`: past `N` and past the syntactic support of every component. -/
def supportM (f_cpoly : Fin L → CompPoly L) (N : ℕ) : ℕ :=
  max N (Finset.univ.sup fun l => CompPoly.supportBound N (f_cpoly l)) + 1



/-! ### Column `Z₁` helpers

The tail operator of `Z₁` at component `l` is `h ↦ π_{>N} shiftDivN (Σ_m b_{lm} · h_m)` with
`b_{lm} = ∂_m f_l(ā)`. Per pair `(l, m)` a constant `c_{lm}` with
`tail (shiftDivN (b_{lm} · x)) ≤ c_{lm} · ‖x‖` is the rational kernel-column maximum
`kerColMaxQ` (`TaylorData.tail_evalBanach_mul_le_ker`). Since `‖h‖` is the sup over
components, the operator bound is `Σ_m c_{lm}` (`TaylorData.Z₁_le_of_pairBound`). The array
`evalArr N abar_Q p` vanishes past the syntactic support window (`evalArr_getD_eq_zero`). -/

omit [NeZero L] in
/-- `evalArr N abar_Q p` vanishes past the syntactic support window `CompPoly.supportBound N p`. -/
theorem evalArr_getD_eq_zero (p : CompPoly L) (abar_Q : Fin L → Array ℚ) (k : ℕ)
    (hk : CompPoly.supportBound N p < k) : (evalArr N abar_Q p).getD k 0 = 0 := by
  simp [evalArr, Array.getD, show ¬ k < CompPoly.supportBound N p + 1 by omega]

end TaylorQ

/-! ## Bound faces on a bundle -/

namespace TaylorData

variable {ν : PosReal} {L N : ℕ} [NeZero L]

omit [NeZero L] in
/-- The rational weighted norm `abarNormQ` of each stored component is nonnegative. -/
theorem abarNormQ_nonneg (d : IVP.TaylorData ν L N) (i : Fin L) :
    0 ≤ abarNormQ N d.abar_Q d.ν_q i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg d.toAtWeight.ν_q_pos.le k)

omit [NeZero L] in
/-- The weighted ℓ¹ norm of the realized component `ā_i` equals the cast of its exact
rational norm `abarNormQ`. -/
theorem norm_abar_eq (d : IVP.TaylorData ν L N) (i : Fin L) :
    ‖d.abar i‖ = (abarNormQ N d.abar_Q d.ν_q i : ℝ) :=
  l1Weighted.norm_eq_ratCast_sum_of_support _ _ _ (d.abar_toSeq_eq i) d.hν N
    (d.toHeadData.abar_Q_getD_eq_zero i)

/-- `Z₂` from one exact-ℚ check of `activeBlockNormQ` at the computed scale
`C_q = ν_q · DLipBoundQ`: the derivative-Lipschitz constant of the polynomial field and its
active components are computed from the syntax at the radii `‖ā_i‖ + r₀`, so every degree is
covered and no constant is supplied by the caller. -/
theorem Z₂_le_of_Q (d : IVP.TaylorData ν L N) (f_cpoly : Fin L → CompPoly L)
    (x₀ : Fin L → ℝ) {r₀ : ℚ} (hr₀ : 0 ≤ r₀) {Z₂ : ℚ}
    (hle : activeBlockNormQ L N (fun l j k => d.A_col l j (k : ℕ)) d.ν_q
      (IVP.TaylorData.approxInverse_tailBound_q (N := N))
      (d.ν_q * DLipBoundQ f_cpoly (fun i => abarNormQ N d.abar_Q d.ν_q i + r₀))
      (activeQ f_cpoly (fun i => abarNormQ N d.abar_Q d.ν_q i + r₀)) ≤ Z₂) :
    ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) (r₀ : ℝ),
      Z₂_norm (d.G (IVP.banachField f_cpoly) x₀) d.abar
        (ContinuousLinearMap.id ℝ (XL1 ν L)) c ≤ (Z₂ : ℝ) * (r₀ : ℝ) := by
  set S : Fin L → ℚ := fun i => abarNormQ N d.abar_Q d.ν_q i + r₀
  have hS0 : ∀ i, (0 : ℚ) ≤ S i := fun i => add_nonneg (abarNormQ_nonneg d i) hr₀
  have hmax : ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) (r₀ : ℝ), ∀ i,
      max ‖c i‖ ‖d.abar i‖ ≤ ((S i : ℚ) : ℝ) := fun c hc i => by
    have hd : ‖c - d.abar‖ ≤ (r₀ : ℝ) := by rw [← dist_eq_norm]; exact hc
    have hci : ‖c i - d.abar i‖ ≤ ‖c - d.abar‖ := norm_le_pi_norm (c - d.abar) i
    have hr : (0 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
    have ha := norm_abar_eq d i
    simp only [S]; push_cast
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (c i) (d.abar i)
    linarith [norm_sub_norm_le (c i) (d.abar i)]
  have hmono : ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) (r₀ : ℝ), ∀ l,
      (f_cpoly l).derivativeLipschitzBound (fun i => max ‖c i‖ ‖d.abar i‖) ≤
        (((f_cpoly l).derivativeLipschitzBound S : ℚ) : ℝ) := fun c hc l => by
    rw [CompPoly.derivativeLipschitzBound_ratCast]
    exact CompPoly.derivativeLipschitzBound_mono _ (fun i => le_max_of_le_left (norm_nonneg _))
      (hmax c hc)
  have hBnn : 0 ≤ DLipBoundQ f_cpoly S :=
    (CompPoly.derivativeLipschitzBound_nonneg (f_cpoly 0) S hS0).trans
      (Finset.le_sup' (fun l => (f_cpoly l).derivativeLipschitzBound S) (Finset.mem_univ 0))
  refine d.Z₂_le_of_compPoly f_cpoly x₀ (activeQ f_cpoly S)
    (B := (DLipBoundQ f_cpoly S : ℝ))
    (fun l => ?_) (by exact_mod_cast hr₀) ?_ ?_
  · have h := activeBlockNorm_component_le d.approxInverse
      (fun l j k => d.A_col l j (k : ℕ)) d.ν_q _ _ (activeQ f_cpoly S)
      (fun _ _ _ _ => rfl) d.hν d.approxInverse_tailBound_eq
      (mul_nonneg d.toAtWeight.ν_q_pos.le hBnn) hle l
    have e : ((DLipBoundQ f_cpoly S : ℚ) : ℝ) * (ν : ℝ) =
        ((d.ν_q * DLipBoundQ f_cpoly S : ℚ) : ℝ) := by
      rw [d.hν]; push_cast; ring
    rw [e]; exact h
  · intro j hj c hc
    have h0 : (f_cpoly j).derivativeLipschitzBound S = 0 := by
      simpa [activeQ] using hj
    refine le_antisymm ?_ (CompPoly.derivativeLipschitzBound_nonneg _ _
      (fun i => le_max_of_le_left (norm_nonneg _)))
    have := hmono c hc j
    rw [h0, Rat.cast_zero] at this
    exact this
  · intro c hc l
    refine (hmono c hc l).trans ?_
    exact_mod_cast Finset.le_sup' (fun l => (f_cpoly l).derivativeLipschitzBound S)
      (Finset.mem_univ l)

omit [NeZero L] in
/-- The rational IVP coefficients at `ā` vanish past `supportM f_cpoly N`, the support index
read off the syntax. -/
theorem ivpCoeffsQ_support (d : IVP.TaylorData ν L N) (f_cpoly : Fin L → CompPoly L)
    (x₀_q : Fin L → ℚ) (l : Fin L) (n : ℕ) (hn : supportM f_cpoly N < n) :
    IVP.ivpCoeffsQ f_cpoly d.abar_Q x₀_q l n = 0 := by
  have hsb : CompPoly.supportBound N (f_cpoly l) ≤
      Finset.univ.sup fun l => CompPoly.supportBound N (f_cpoly l) :=
    Finset.le_sup (f := fun l => CompPoly.supportBound N (f_cpoly l)) (Finset.mem_univ l)
  unfold supportM at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [IVP.ivpCoeffsQ]
  rw [d.toHeadData.abar_Q_getD_eq_zero l (m + 1) (by omega), CompPoly.evalCoeff,
    CompPoly.evalCoeffSeq_eq_zero_of_support N (f_cpoly l) _
      (fun i k hk => d.toHeadData.abar_Q_getD_eq_zero i k hk) m (by omega)]
  ring

omit [NeZero L] in
/-- The real IVP coefficients `F(ā)` of a `CompPoly` field vanish past `supportM f_cpoly N`, for
every real initial value `x₀` (`x₀` enters `ivpCoeffs` only at `n = 0`, and `n > 0` here): the
rational bridge at zero initial data and `ivpCoeffsQ_support`. -/
theorem ivpCoeffs_abar_eq_zero_of_compPoly (d : IVP.TaylorData ν L N)
    (f_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ) (l : Fin L) (n : ℕ)
    (hn : supportM f_cpoly N < n) :
    IVP.ivpCoeffs (fun a j => (f_cpoly j).evalBanach a) x₀ d.abar l n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by unfold supportM at hn; omega⟩
  have h := d.ivpCoeffs_abar_eq_cast_of_compPoly f_cpoly 0 0 (fun _ => by simp) l (m + 1)
  rw [ivpCoeffsQ_support d f_cpoly 0 l (m + 1) hn, Rat.cast_zero] at h
  exact h





omit [NeZero L] in
/-- Every entry of `evalArr N d.abar_Q p` (in or past the support window) is the exact
coefficient `p.evalCoeff d.abar_Q k`. -/
theorem evalArr_getD (d : IVP.TaylorData ν L N) (p : CompPoly L) (k : ℕ) :
    (evalArr N d.abar_Q p).getD k 0 = p.evalCoeff d.abar_Q k := by
  by_cases hk : k < CompPoly.supportBound N p + 1
  · simp [evalArr, Array.getD, hk]
  · rw [CompPoly.evalCoeff, CompPoly.evalCoeffSeq_eq_zero_of_support N p _
      (fun i n hn => d.toHeadData.abar_Q_getD_eq_zero i n hn) k (by omega)]
    simp [evalArr, Array.getD, hk]


omit [NeZero L] in
/-- **Per-pair soundness through the kernel test**: the tail of `shiftDivN (p(ā) · x)` is at most
`kerColMaxQ p · ‖x‖`. -/
theorem tail_evalBanach_mul_le_ker (d : IVP.TaylorData ν L N) (p : CompPoly L)
    (x : l1Weighted ν) :
    ∑' n, |l1Weighted.toSeq (shiftDivN (p.evalBanach d.abar * x)) (n + (N + 1))| *
        (ν : ℝ) ^ (n + (N + 1)) ≤ (kerColMaxQ N d.abar_Q d.ν_q p : ℝ) * ‖x‖ := by
  have hb : ∀ k, l1Weighted.toSeq (p.evalBanach d.abar) k =
      ((evalArr N d.abar_Q p).getD k 0 : ℝ) := fun k => by
    rw [p.toSeq_evalBanach_eq_evalCoeff d.abar d.abar_Q d.abar_toSeq_eq k, evalArr_getD d]
  refine tailTsum_shiftDivN_mul_le_of_check (d := CompPoly.supportBound N p) _
    (fun k hk => by rw [hb, evalArr_getD_eq_zero p d.abar_Q k hk, Rat.cast_zero])
    (fun k => |(evalArr N d.abar_Q p).getD k 0| * d.ν_q ^ (k + 1))
    (fun k _ => le_of_eq ?_) (fun j hj => le_sup' _ (mem_range.2 (Nat.lt_succ_of_le hj))) x
  rw [symbolMass, hb, Real.norm_eq_abs, d.hν]
  push_cast
  rfl

omit [NeZero L] in
/-- The derivative of a `CompPoly` component at `ā`, as a sum of left multiplications. -/
theorem fderiv_banachField_apply (d : IVP.TaylorData ν L N) (f_cpoly : Fin L → CompPoly L)
    (h : XL1 ν L) (l : Fin L) :
    (fderiv ℝ (fun a => IVP.banachField f_cpoly a l) d.abar) h =
      ∑ m : Fin L, ((f_cpoly l).pderiv m).evalBanach d.abar * h m :=
  fderiv_banachField_apply' f_cpoly d.abar h l

omit [NeZero L] in
/-- A tail bound `tail (shiftDivN (b · x)) ≤ c · ‖x‖` for every `x` forces `0 ≤ c`: test it at
the atom `δ₀`, whose norm is its weight `ν⁰ > 0`. -/
private theorem pairBound_nonneg (b : l1Weighted ν) {c : ℝ}
    (hc : ∀ x : l1Weighted ν,
      ∑' n, |l1Weighted.toSeq (shiftDivN (b * x)) (n + (N + 1))| * (ν : ℝ) ^ (n + (N + 1)) ≤
        c * ‖x‖) : 0 ≤ c := by
  have hx : 0 < ‖(l1Weighted.single 0 1 : l1Weighted ν)‖ := by
    rw [l1Weighted.norm_single, abs_one, pow_zero, one_mul]
    exact one_pos
  exact nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (pow_nonneg ν.2.le _)).trans (hc _)) hx

/-- **Generic-`L` `Z₁` face from per-pair tail bounds**: the finite Jacobian check `hDF`, per-pair
constants `c l m` with `tail (shiftDivN ((∂_m f_l)(ā) · x)) ≤ c l m · ‖x‖`, and one ℚ inequality
`Σ_m c l m ≤ Z₁` per component give the `Z₁` operator bound, through
`TaylorData.Z₁_le_exact_of_compPoly`. The per-pair producer is `kerColMaxQ`
(`tail_evalBanach_mul_le_ker`); the constants carry no sign hypothesis. -/
theorem Z₁_le_of_pairBound (d : IVP.TaylorData ν L N) (f_cpoly : Fin L → CompPoly L)
    (x₀ : Fin L → ℝ)
    (hDF : ∀ (j m : Fin L) (row col : Fin (N + 1)),
      (d.DF_col j m (col : ℕ)).getD (row : ℕ) 0 =
        IVP.ivp_DF_of_Dφ_nat
          (fun j m k => ((f_cpoly j).pderiv m).evalCoeff d.abar_Q k)
          j m (row : ℕ) (col : ℕ))
    (c : Fin L → Fin L → ℚ)
    (hc : ∀ (l m : Fin L) (x : l1Weighted ν),
      ∑' n, |l1Weighted.toSeq (shiftDivN (((f_cpoly l).pderiv m).evalBanach d.abar * x))
          (n + (N + 1))| * (ν : ℝ) ^ (n + (N + 1)) ≤ (c l m : ℝ) * ‖x‖)
    {Z₁ : ℚ} (hle : ∀ l, ∑ m : Fin L, c l m ≤ Z₁) :
    Z₁_norm (d.G (IVP.banachField f_cpoly) x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((IVP.TaylorData.composedApprox d).toCLM (ν := ν)) ≤ (Z₁ : ℝ) := by
  have hc0 : ∀ l m, (0 : ℝ) ≤ c l m := fun l m => pairBound_nonneg _ (hc l m)
  have hC : (0 : ℝ) ≤ (Z₁ : ℝ) :=
    (Finset.sum_nonneg fun m _ => hc0 0 m).trans (by exact_mod_cast hle 0)
  refine d.Z₁_le_exact_of_compPoly f_cpoly x₀
    (d.composedApprox_eq_fderiv_G_fin_of_compPoly f_cpoly x₀ hDF)
    (fun h l => (fderiv ℝ (fun a => IVP.banachField f_cpoly a l) d.abar) h)
    (fun _ _ => rfl) hC (fun h l => ?_) le_rfl
  rw [fderiv_banachField_apply d f_cpoly h l]
  refine (RadiiPolynomial.tail_shiftDivN_sum_le Finset.univ _).trans ?_
  refine (Finset.sum_le_sum fun m _ =>
    (hc l m (h m)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h m) (hc0 l m))).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast hle l


/-- **Column `Z₁` face through the kernel test (generic in `L`)**: the finite Jacobian check
`hDF` and one ℚ inequality `Σ_m kerColMaxQ (∂_m f_l) ≤ Z₁` per component. -/
theorem Z₁_le_ker_of_Q (d : IVP.TaylorData ν L N) (f_cpoly : Fin L → CompPoly L)
    (x₀ : Fin L → ℝ)
    (hDF : ∀ (j m : Fin L) (row col : Fin (N + 1)),
      (d.DF_col j m (col : ℕ)).getD (row : ℕ) 0 =
        IVP.ivp_DF_of_Dφ_nat
          (fun j m k => ((f_cpoly j).pderiv m).evalCoeff d.abar_Q k)
          j m (row : ℕ) (col : ℕ))
    {Z₁ : ℚ} (hle : ∀ l, ∑ m : Fin L, kerColMaxQ N d.abar_Q d.ν_q ((f_cpoly l).pderiv m) ≤ Z₁) :
    Z₁_norm (d.G (IVP.banachField f_cpoly) x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((IVP.TaylorData.composedApprox d).toCLM (ν := ν)) ≤ (Z₁ : ℝ) :=
  d.Z₁_le_of_pairBound f_cpoly x₀ hDF
    (fun l m => kerColMaxQ N d.abar_Q d.ν_q ((f_cpoly l).pderiv m))
    (fun _ _ => tail_evalBanach_mul_le_ker d _) hle

end TaylorData

section Y₀Q

variable {L N : ℕ} [NeZero L]

/-- Exact rational weighted mass of the Taylor-preconditioned residual. -/
def Y₀Q (N : ℕ) (A_col : Fin L → Fin L → ℕ → Array ℚ)
    (abar_Q : Fin L → Array ℚ) (ν_q : ℚ)
    (f : Fin L → CompPoly L) (x₀q : Fin L → ℚ) (l : Fin L) : ℚ :=
  ∑ n ∈ Finset.Icc 0 (supportM f N),
    |blockActionQ (N := N) (fun l j k => A_col l j k.val)
      (fun _ n => 1 / (n : ℚ)) (ivpCoeffsQ f abar_Q x₀q) l n| * ν_q ^ n

end Y₀Q

/-! ## Taylor-specific checks on the shared finite input -/

namespace HeadData

variable {L N : ℕ} [NeZero L]

/-- `Z₂` clause: `activeBlockNormQ` at the computed scale `ν_q · DLipBoundQ` and the computed
active set, both at the radii `‖āᵢ‖ + r₀`. -/
abbrev ChecksZ₂ (q : HeadData L N) (f_cpoly : Fin L → CompPoly L) (r₀ Z₂ : ℚ) : Prop :=
  activeBlockNormQ L N (fun l j k => q.A_col l j (k : ℕ)) q.ν_q
    (IVP.TaylorData.approxInverse_tailBound_q (N := N))
    (q.ν_q * DLipBoundQ f_cpoly (fun i => abarNormQ N q.abar_Q q.ν_q i + r₀))
    (activeQ f_cpoly (fun i => abarNormQ N q.abar_Q q.ν_q i + r₀)) ≤ Z₂

/-- Kernel `Z₁` clause: `Σ_m kerColMaxQ (∂_m f_l) ≤ Z₁` for every component (decidable). -/
abbrev ChecksZ₁ker (q : HeadData L N) (f_cpoly : Fin L → CompPoly L) (Z₁ : ℚ) : Prop :=
  ∀ l, ∑ m : Fin L, kerColMaxQ N q.abar_Q q.ν_q ((f_cpoly l).pderiv m) ≤ Z₁

/-- `Y₀` clause: the rational residual mass `Y₀Q` of every component is at most `Y₀`
(decidable). -/
abbrev ChecksY₀ (q : HeadData L N) (f : Fin L → CompPoly L)
    (x₀q : Fin L → ℚ) (Y₀ : ℚ) : Prop :=
  ∀ l, Y₀Q N q.A_col q.abar_Q q.ν_q f x₀q l ≤ Y₀

/-- The kernel `Z₁` clause, with finite comparison agreement, bounds the `Z₁` operator norm of
the realization. -/
theorem Z₁ker_sound (q : HeadData L N) {ν : PosReal} (hν : (ν : ℝ) = ((q.ν_q : ℚ) : ℝ))
    (f_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ) {Z₁ : ℚ} (hDF : q.TaylorJacobianAgrees f_cpoly)
    (h : q.ChecksZ₁ker f_cpoly Z₁) :
    Z₁_norm ((q.taylor ν hν).G (IVP.banachField f_cpoly) x₀) (q.taylor ν hν).abar
      (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((IVP.TaylorData.composedApprox (q.taylor ν hν)).toCLM (ν := ν)) ≤ (Z₁ : ℝ) :=
  TaylorData.Z₁_le_ker_of_Q (q.taylor ν hν) f_cpoly x₀ hDF h

section Sound

variable (q : HeadData L N) {ν : PosReal} (hν : (ν : ℝ) = ((q.ν_q : ℚ) : ℝ))

/-- The `Z₂` clause, at a nonnegative radius `r₀`, gives the `Z₂` bound `Z₂ · r₀` on the
closed ball of radius `r₀` around the realized `ā`. -/
theorem Z₂_sound (f_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ) {r₀ Z₂ : ℚ} (hr₀ : 0 ≤ r₀)
    (h : q.ChecksZ₂ f_cpoly r₀ Z₂) :
    ∀ c ∈ Metric.closedBall ((q.taylor ν hν).abar : XL1 ν L) (r₀ : ℝ),
      Z₂_norm ((q.taylor ν hν).G (IVP.banachField f_cpoly) x₀) (q.taylor ν hν).abar
        (ContinuousLinearMap.id ℝ (XL1 ν L)) c ≤ (Z₂ : ℝ) * (r₀ : ℝ) :=
  TaylorData.Z₂_le_of_Q (q.taylor ν hν) f_cpoly x₀ hr₀ h

end Sound

/-- A finite rational check supplies the real Taylor residual bound. -/
theorem Y₀_sound (q : HeadData L N) {ν : PosReal}
    (hν : (ν : ℝ) = ((q.ν_q : ℚ) : ℝ))
    (f : Fin L → CompPoly L) (x₀ : Fin L → ℝ) (x₀q : Fin L → ℚ)
    (hx₀ : ∀ l, x₀ l = (x₀q l : ℝ)) {Y₀ : ℚ}
    (h : q.ChecksY₀ f x₀q Y₀) :
    Y₀_norm ((q.taylor ν hν).G (IVP.banachField f) x₀)
      (q.taylor ν hν).abar
      (ContinuousLinearMap.id ℝ (XL1 ν L)) ≤ (Y₀ : ℝ) := by
  let d := q.taylor ν hν
  have hCq : (0 : ℚ) ≤ Y₀ :=
    (Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _)
      (pow_nonneg d.toAtWeight.ν_q_pos.le n))).trans (h 0)
  have hC : (0 : ℝ) ≤ Y₀ := by exact_mod_cast hCq
  change ‖d.G (banachField f) x₀ d.abar‖ ≤ _
  apply ivp_Y₀_le d.approxInverse (banachField f) x₀ _ d.abar
    (supportM f N) (by unfold supportM; omega)
    (d.ivpCoeffs_abar_eq_zero_of_compPoly f x₀) hC
  intro l
  have heq : ∀ n,
      d.approxInverse.action (ivpCoeffs (banachField f) x₀ d.abar) l n =
        (blockActionQ (N := N) (fun l j k => q.A_col l j k.val)
          (fun _ n => 1 / (n : ℚ)) (ivpCoeffsQ f q.abar_Q x₀q) l n : ℝ) := fun n =>
    d.approxInverse.action_eq_blockActionQ _ _
      (fun _ _ _ _ => rfl)
      (fun l n hn => by rw [d.htail_diag_inv l n hn]; push_cast; rfl)
      _ _ (d.ivpCoeffs_abar_eq_cast_of_compPoly f x₀ x₀q hx₀) l n
  simp_rw [heq, hν]
  exact_mod_cast h l

end HeadData

/-- Rational validation choices for the Taylor kernel-column route. -/
structure TaylorCertQ where
  Y₀ : ℚ
  Z₀ : ℚ
  Z₁ : ℚ
  Z₂ : ℚ
  r₀ : ℚ

namespace TaylorCertQ

variable {L N : ℕ} [NeZero L]

/-- Executable inequalities for a prescribed finite input, field and anchor.
The comparison head's agreement is independent of these inequalities. -/
abbrev Checks (C : TaylorCertQ) (q : HeadData L N)
    (f : Fin L → CompPoly L) (p : Fin L → ℚ) (slot : Z₀Slot) (gridDen : ℕ) : Prop :=
  q.ChecksY₀ f p C.Y₀ ∧ q.ChecksZ₀By slot gridDen C.Z₀ ∧
    q.ChecksZ₁ker f C.Z₁ ∧ q.ChecksZ₂ f C.r₀ C.Z₂ ∧
    0 < C.r₀ ∧ C.Z₂ * C.r₀ ^ 2 - (1 - C.Z₀ - C.Z₁) * C.r₀ + C.Y₀ < 0

/-- Interpret the numerical checks as existence and uniqueness for the
returned map and supply raw-row equivalence for the same root. The anchor's
real value is the canonical cast of its executable description. -/
theorem certify (C : TaylorCertQ) (q : HeadData L N) {ν : PosReal}
    (hν : (ν : ℝ) = (q.ν_q : ℝ))
    (f : Fin L → CompPoly L) (p : Fin L → ℚ) (slot : Z₀Slot) (gridDen : ℕ)
    (hDF : q.TaylorJacobianAgrees f) (h : C.Checks q f p slot gridDen) :
    let d := q.taylor ν hν
    let x₀ := fun l => (p l : ℝ)
    (∃! a ∈ Metric.closedBall d.abar (C.r₀ : ℝ), d.G (banachField f) x₀ a = 0) ∧
    ∀ a, d.G (banachField f) x₀ a = 0 ↔ ∀ l n, ivpCoeffs (banachField f) x₀ a l n = 0 := by
  dsimp only
  obtain ⟨hY₀, hZ₀, hZ₁, hZ₂, hr, hneg⟩ := h
  let d := q.taylor ν hν
  let x₀ := fun l => (p l : ℝ)
  have hrR : (0 : ℝ) < (C.r₀ : ℝ) := by exact_mod_cast hr
  have hY := q.Y₀_sound hν f x₀ p (fun _ => rfl) hY₀
  have hA := q.defectBy_sound hν (taylorTail N) slot gridDen hZ₀
  have hD := q.Z₁ker_sound hν f x₀ hDF hZ₁
  have hLip := q.Z₂_sound hν f x₀ hr.le hZ₂
  have hPoly := generalRadiiPolynomial_neg_of_Q_const C.Y₀ C.Z₀ C.Z₁ C.Z₂ C.r₀ hneg
  exact ⟨d.existsUnique_of_compPoly f x₀ hrR hY hA hD hLip hPoly, fun _ =>
    d.G_eq_zero_iff_ivpCoeffs_eq_zero (banachField f) x₀
      (d.defect_finBlockNorm_lt_one_of_radii (banachField f) x₀ hrR hY hA hD hLip hPoly)⟩

end TaylorCertQ

end IVP
