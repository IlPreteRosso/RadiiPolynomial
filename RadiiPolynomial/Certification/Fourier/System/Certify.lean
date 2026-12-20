import RadiiPolynomial.Certification.Fourier.System.SoundColumns

/-!
# The end theorems of the rational record

Under the two decidable predicates of a record `Q : SystemFourierLeafQ L T`, for every real `ε`
with `|ε| ≤ epsBar`:

* `existsUnique`: the ORIGINAL coefficient equations (original symbol `Q.μ`, original generated
  rows `Q.f`, original forcing `Q.g ε`) have exactly one zero in the closed ball of radius `r₀`
  about the centre, for the maximum of the unweighted complex `ℓ¹` norms. The row mix is
  internal: `existsUnique_mixed` is `PolynomialSystem.existsUnique_rawF_jacXL` at the mixed data
  and the soundness lemmas of `SoundBasic.lean` and `SoundColumns.lean`; `rawF_mix_zero_iff`
  returns it to the original rows (`PolynomialSystem.rawF_rowMix_zero_iff` at the generated rows,
  no polynomial word problem).
* `exists_real_solution`: that same zero is conjugate-symmetric
  (`PolynomialSystem.conjSymmetric_of_unique_rawF`), and its real realizations satisfy the
  conclusions of `SystemTransfer.system_transfer_mixed_real`: the system in matrix form with
  `Q.c₀R`, `Q.c₁R`, `Q.c₂R` and the generated rows `Q.f`.

**The binding step.** A consumer binds the record's objects to its own and rewrites the two end
theorems: the centre `Q.xBar` through `coeff_xBar` and the forcing `Q.g ε` through `coeff_g`
(any atom list by the sum over its atoms `toC_pairCoeff_eq_sum` of
`Certification/Fourier/Head.lean`, a mapped list `l.map g` with `List.map_map`; short literal
lists by its simp cases `toC_pairCoeff_cons` and `toC_pairCoeff_nil`, zero data through
`FinCoeff.atoms_zero`), the symbol `Q.μ` through `μ_apply`, the rows `Q.f` through `rawEval_f`,
the radius `Q.r₀` and the range `Q.epsBar` by `norm_num`. A residual that the consumer states as a
`PolynomialSystem.rawF` of its own symbol, rows and forcing is then one application of
`PolynomialSystem.rawF_congr`; a residual stated by explicit formulas is read back row by row:
unfold `PolynomialSystem.rawF` at each row and rewrite with the same lemmas.
The ball `closedBall Q.xBar r₀` is in the maximum norm of the
product (`dist_pi_le_iff`), and the norm of each component is `‖x‖ = ∑' n, ‖coeff x n‖` by
`WeightedLp.norm_eq_tsum_coeff` and `weight_eq_one`. `exists_real_solution` becomes scalar
equations through the simp lemmas `c₀R_apply`, `c₁R_apply`, `c₂R_apply` and `evalBanach_f`, and
its forcing through `realRealization_g` and `realRealization_coeff_toX`.
-/

open scoped ENNReal NNReal Matrix ComplexConjugate
open MvPolyBridge

namespace RadiiPolynomial.Certification.Fourier.System

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier
open Metric

namespace SystemFourierLeafQ

variable {L T : ℕ} (Q : SystemFourierLeafQ L T)

/-- Every coefficient family of the carrier is absolutely summable (unit weight). -/
private theorem summable_coeff (x : X) : Summable fun n => ‖coeff x n‖ :=
  summable_norm_coeff_one (c := 1) one_pos (fun n => (weight_eq_one n).ge) x

/-- Conjugate symmetry checked on `[−W, W]` and atoms in `[−W, W]` give conjugate symmetry of the
complex coefficients at every mode. -/
private theorem toC_pairCoeff_neg {a : FinCoeff ℤ GaussianRat} {W : ℕ}
    (hb : ∀ p ∈ a.atoms, |p.1| ≤ (W : ℤ))
    (hs : ∀ n ∈ idx W, pairCoeff a (-n) = cconj (pairCoeff a n)) (n : ℤ) :
    toC (pairCoeff a (-n)) = starRingEnd ℂ (toC (pairCoeff a n)) := by
  by_cases hn : |n| ≤ (W : ℤ)
  · rw [hs n (mem_idx.2 (abs_le.1 hn)), toC_cconj]
  · rw [pairCoeff, pairCoeff, FinCoeff.coeff_eq_zero_of_band hb (not_le.1 hn),
      FinCoeff.coeff_eq_zero_of_band hb (n := -n) (by rw [abs_neg]; exact not_le.1 hn), toC_ofG,
      map_zero, map_zero]

/-- **The mixed system has one zero** in the ball (the family theorem at the mixed data). -/
theorem existsUnique_mixed (hL : Q.Checks) (hC : Q.ChunkChecks) (ε : ℝ) (hε : |ε| ≤ Q.epsBar) :
    ∃! a ∈ closedBall Q.xBar (Q.r₀ : ℝ),
      PolynomialSystem.rawF Q.μmix Q.fmix (Q.gmix ε) a = 0 :=
  PolynomialSystem.existsUnique_rawF_jacXL rowBound Q.F Q.μmix (Q.hd_sound hL) Q.MhOp Q.fmix
    (Q.gmix ε) (Q.hμ_sound hL) (Q.r₀_pos hL) (Q.Y₀_sound hL hC ε hε) (Q.Z₀_sound hL hC)
    (Q.Z₁_sound hL hC) (Q.N_sound hL) (Q.hb_sound hL hC) (Q.AX_sound hL hC) (Q.Z₂_sound hL)
    (Q.rad_sound hL)

/-- **The row mix keeps the zero set**: the mixed equations vanish exactly where the original
ones do. -/
theorem rawF_mix_zero_iff (hL : Q.Checks) (ε : ℝ) (a : Fin L → X) :
    PolynomialSystem.rawF Q.μmix Q.fmix (Q.gmix ε) a = 0 ↔
      PolynomialSystem.rawF Q.μ Q.f (Q.g ε) a = 0 := by
  rw [Q.μmix_eq]
  exact PolynomialSystem.rawF_rowMix_zero_iff Q.SC (Q.injective_SC hL) Q.μ Q.f Q.fmix (Q.g ε)
    (Q.gmix ε) a (fun i n => Q.rawEval_fmix_eq_sum _ i n) (Q.coeff_gmix_eq_sum ε)

/-- **The end theorem**: the ORIGINAL equations (symbol `Q.μ`, generated rows `Q.f`, forcing
`Q.g ε`) have exactly one zero in the closed ball of radius `r₀` about the centre, for every
real `|ε| ≤ epsBar`. -/
theorem existsUnique (hL : Q.Checks) (hC : Q.ChunkChecks) (ε : ℝ) (hε : |ε| ≤ Q.epsBar) :
    ∃! a ∈ closedBall Q.xBar (Q.r₀ : ℝ), PolynomialSystem.rawF Q.μ Q.f (Q.g ε) a = 0 := by
  simpa only [Q.rawF_mix_zero_iff hL ε] using Q.existsUnique_mixed hL hC ε hε

/-- The original symbol is conjugate-symmetric (real matrices). -/
theorem μ_conj (n : ℤ) (i j : Fin L) : Q.μ (-n) i j = starRingEnd ℂ (Q.μ n i j) := by
  simp only [μ, SystemTransfer.symbol2_apply, Matrix.map_apply, map_sub, map_add, map_mul,
    map_pow, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

/-- The original forcing is conjugate-symmetric (checked on `g₀`, `g₁`; `ε` real). -/
theorem g_conj (hL : Q.Checks) (ε : ℝ) (i : Fin L) (n : ℤ) :
    coeff (Q.g ε i) (-n) = starRingEnd ℂ (coeff (Q.g ε i) n) := by
  rw [Q.coeff_g, Q.coeff_g, toC_pairCoeff_neg (hL.band_g₀ i) (hL.conj_g₀ i),
    toC_pairCoeff_neg (hL.band_g₁ i) (hL.conj_g₁ i), map_add, map_mul, Complex.conj_ofReal]

/-- The centre is conjugate-symmetric (checked). -/
theorem xBar_conj (hL : Q.Checks) (i : Fin L) (n : ℤ) :
    coeff (Q.xBar i) (-n) = starRingEnd ℂ (coeff (Q.xBar i) n) := by
  rw [Q.coeff_xBar, Q.coeff_xBar, toC_pairCoeff_neg (hL.band_centre i) (hL.conj_centre i)]

/-- The original principal matrix is invertible (from `Pinv · S · principal = 1`). -/
theorem isUnit_det_principal (hL : Q.Checks) :
    IsUnit (SystemTransfer.principal Q.second Q.c₁R Q.c₂R).det := by
  have hP : Q.principalMix = Q.S * SystemTransfer.principal Q.second Q.c₁ Q.c₂ := by
    ext i j
    cases h : Q.second j <;>
      simp [principalMix, SystemTransfer.principal, c₁m, c₂m, Matrix.mul_apply, h]
  have hR : SystemTransfer.principal Q.second Q.c₁R Q.c₂R =
      (SystemTransfer.principal Q.second Q.c₁ Q.c₂).map (Rat.castHom ℝ) := by
    ext i j
    cases h : Q.second j <;> simp [SystemTransfer.principal, c₁R, c₂R, matR, h]
  rw [hR]
  refine Matrix.isUnit_det_of_left_inverse (B := (Q.Pinv * Q.S).map (Rat.castHom ℝ)) ?_
  rw [← Matrix.map_mul, Matrix.mul_assoc, ← hP, hL.pinv, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The mask condition on the real second-order matrix. -/
theorem c₂R_mask (hL : Q.Checks) : ∀ i j, Q.second j = false → Q.c₂R i j = 0 := by
  intro i j hj
  simp [c₂R, matR, hL.mask i j hj]

/-- The real realization of the original forcing: constant part plus `ε` times slope. -/
theorem realRealization_g (ε t : ℝ) (i : Fin L) :
    realRealization (coeff (Q.g ε i)) t =
      realRealization (coeff (toX (Q.g₀ i))) t + ε * realRealization (coeff (toX (Q.g₁ i))) t := by
  simp only [realRealization, g, coeff_add]
  rw [realization_add (summable_coeff _) (summable_coeff _), coeff_smul, realization_smul,
    Complex.add_re, Complex.re_ofReal_mul]

/-- **The real return**: the zero of `existsUnique` (the same selected witness) lies in the ball,
solves the original equations, is unique there, is conjugate-symmetric and absolutely summable,
its real realizations are the sums of its Fourier series, are `2π`-periodic, differentiable,
twice differentiable on the mask, and solve the system in matrix form
`∑ j, (c₂ u_j'' + c₁ u_j' + c₀ u_j) − f_l(u) − G_l = 0` with the generated rows `Q.f` and the
real realization `G_l` of the original forcing. -/
theorem exists_real_solution (hL : Q.Checks) (hC : Q.ChunkChecks) (ε : ℝ)
    (hε : |ε| ≤ Q.epsBar) :
    ∃ a : Fin L → X, a ∈ closedBall Q.xBar (Q.r₀ : ℝ) ∧
      PolynomialSystem.rawF Q.μ Q.f (Q.g ε) a = 0 ∧
      (∀ b ∈ closedBall Q.xBar (Q.r₀ : ℝ), PolynomialSystem.rawF Q.μ Q.f (Q.g ε) b = 0 → b = a) ∧
      (∀ j n, coeff (a j) (-n) = conj (coeff (a j) n)) ∧
      (∀ j, Summable fun n => ‖coeff (a j) n‖) ∧
      (∀ j (t : ℝ), HasSum (fun n : ℤ => coeff (a j) n * Complex.exp (n * t * Complex.I))
        ((realRealization (coeff (a j)) t : ℝ) : ℂ)) ∧
      (∀ j, Function.Periodic (realRealization (coeff (a j))) (2 * Real.pi)) ∧
      (∀ j, Differentiable ℝ (realRealization (coeff (a j)))) ∧
      (∀ j, Q.second j = true → Differentiable ℝ (deriv (realRealization (coeff (a j))))) ∧
      ∀ l (t : ℝ), ∑ j, (Q.c₂R l j * deriv (deriv (realRealization (coeff (a j)))) t +
          Q.c₁R l j * deriv (realRealization (coeff (a j))) t +
          Q.c₀R l j * realRealization (coeff (a j)) t) -
        (Q.f l).evalBanach (fun j => realRealization (coeff (a j)) t) -
        realRealization (coeff (Q.g ε l)) t = 0 := by
  obtain ⟨a, ⟨ha, hz⟩, hu⟩ := Q.existsUnique hL hC ε hε
  have hs : ∀ j, Summable fun n => ‖coeff (a j) n‖ := fun j => summable_coeff (a j)
  have hsym := PolynomialSystem.conjSymmetric_of_unique_rawF (fun _ => rfl) Q.μ Q.f (Q.g ε)
    Q.xBar a (Q.r₀ : ℝ) Q.μ_conj (Q.g_conj hL ε) (Q.xBar_conj hL)
    (fun b hb hbz => hu b ⟨hb, hbz⟩) ha hz
  obtain ⟨hp, hd, hd₂, hE⟩ := SystemTransfer.system_transfer_mixed_real Q.second Q.c₀R Q.c₁R
    Q.c₂R (Q.c₂R_mask hL) (Q.isUnit_det_principal hL) Q.f hs (fun l => summable_coeff (Q.g ε l))
    hsym (fun l n => congrFun (congrFun hz l) n)
  refine ⟨a, ha, hz, fun b hb hbz => hu b ⟨hb, hbz⟩, hsym, hs, fun j t => ?_, hp, hd, hd₂, hE⟩
  rw [ofReal_realRealization (hsym j) t]
  exact hasSum_realization (hs j) t

end SystemFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier.System
