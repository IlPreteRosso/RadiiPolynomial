import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Eigenpair.Certificate
import RadiiPolynomial.Applications.Fourier.EigenpairBox

/-!
# The certified Duffing eigenpair in a box with two radii

The data of `Eigenpair/Certificate` (centre `ybar = (v̄, λ̄)`, the bordered head inverse, the
potential `q = −2 u*`, the stored bounds) certify the eigenpair `(v, λ)` of the Duffing
linearization in the box `‖v − v̄‖ ≤ 1/30`, `|λ − λ̄| ≤ 13/100` by the two row inequalities of
`existsUnique_eigenMap_eq_zero_box`: there is exactly one solution of (E1), (E2) in the box
(`duffing_eigenpair_box`). Every rational hypothesis is one stored check of `Eigenpair/Numbers`
or the sharper `Y₀` bound of `Eigenpair/Certificate`; the two row inequalities are one
`decide +kernel` call (`checks_box`).

A ball about `ybar` in the max norm of `XR × ℝ` contains the box exactly when its radius is at
least `13/100 = max(1/30, 13/100)`, so this is the radius at which the one-radius theorem would
have to certify uniqueness in a set containing the box. At every radius `r ≥ 13/100` the
one-radius inequality of the same bounds fails (`not_generalRadiiPolynomial_neg_of_le`); at the
smaller radius `1/30` it holds, but its closed ball does not contain the box.

The remainder form `existsUnique_eigenMap_eq_zero_box_remainder` reads the invariance off the
value of the bilinear part at the increments and the contraction off a separate weight. On the
same stored data it certifies the box `‖v − v̄‖ ≤ 1/30`, `|λ − λ̄| ≤ 1/5` at the weight `(10, 7)`
(`duffing_eigenpair_box_remainder`, one `decide +kernel` call `checks_box_remainder`). The
two-row theorem of the derivative form fails at every `rl ≥ 1/5`, whatever `rv ≥ 0`: its first
contraction row `K₁₁ rv + K₁₂ rl < rv` is false there (`not_boxRow_one_of_le`), since
`z₁₁ + Z₁ + 2 max(sM, t) rl ≥ 1`.
-/

open scoped ENNReal NNReal DiscreteConvolution ComplexConjugate

noncomputable section

namespace FourierDuffing.Polynomial.Eigenpair

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier.Eigenpair
open RadiiPolynomial.Fourier.Duffing
open FourierDuffing.Polynomial.Eigenpair.Numbers
open RadiiPolynomial.Certification.Fourier (qabs qabs_eq)

section BoxChecks

/-- The block `(v, v)` of the matrix at radii `(rv, rl)`: `z₁₁ + Z₁ + max(sM, t) rl + 2 sm rv`. -/
def boxK11Q (rv rl : ℚ) : ℚ := z11Q + Z1eQ + (max sMQ tQ * rl + 2 * smQ * rv)

/-- The block `(v, λ)`: `‖Mv v̄‖ + max(sM, t) rv`. -/
def boxK12Q (rv : ℚ) : ℚ := nMvvQ + max sMQ tQ * rv

/-- The block `(λ, v)`: `z₂₁ + Z₁ + sψ rl + 2 |c| rv`. -/
def boxK21Q (rv rl : ℚ) : ℚ := z21Q + Z1eQ + (spsiQ * rl + 2 * qabs cQ * rv)

/-- The block `(λ, λ)`: `|1 + b(ψ, v̄)| + sψ rv`. -/
def boxK22Q (rv : ℚ) : ℚ := essQ + spsiQ * rv

/-- The two row inequalities of invariance and of strict contraction at radii `(rv, rl)`, with
the residual bound `YsharpQ` in both rows. -/
def ChecksBox (rv rl : ℚ) : Prop :=
  YsharpQ + (boxK11Q rv rl * rv + boxK12Q rv * rl) ≤ rv ∧
  YsharpQ + (boxK21Q rv rl * rv + boxK22Q rv * rl) ≤ rl ∧
  boxK11Q rv rl * rv + boxK12Q rv * rl < rv ∧
  boxK21Q rv rl * rv + boxK22Q rv * rl < rl

instance (rv rl : ℚ) : Decidable (ChecksBox rv rl) := by
  unfold ChecksBox
  infer_instance

/-- **The certificate call** for the box `1/30 × 13/100`: one `decide +kernel`. -/
theorem checks_box : ChecksBox (1 / 30) (13 / 100) := by decide +kernel

/-- The one-radius comparison at `r₀ = 13/100`: the radii polynomial is nonnegative there and
increasing from there on (`1 − Z₀ − Z₁ ≤ 2 Z₂ r₀`). -/
def ChecksOneRadius : Prop :=
  0 ≤ Z2eQ * (13 / 100) ^ 2 - (1 - Z0eQ - Z1eQ) * (13 / 100) + YsharpQ ∧
  1 - Z0eQ - Z1eQ ≤ 2 * Z2eQ * (13 / 100) ∧
  0 ≤ Z2eQ

instance : Decidable ChecksOneRadius := by
  unfold ChecksOneRadius
  infer_instance

/-- **The certificate call** for the comparison: one `decide +kernel`. -/
theorem checks_one_radius : ChecksOneRadius := by decide +kernel

/-- The two invariance rows of the remainder form at radii `(rv, rl)`, with the residual bound
`YsharpQ` in both rows, and its two contraction rows at the weight `(ηv, ηl)`. -/
def ChecksBoxRemainder (rv rl ηv ηl : ℚ) : Prop :=
  YsharpQ + ((z11Q + Z1eQ) * rv + nMvvQ * rl) + (max sMQ tQ * rl + smQ * rv) * rv ≤ rv ∧
  YsharpQ + ((z21Q + Z1eQ) * rv + essQ * rl) + (spsiQ * rl + qabs cQ * rv) * rv ≤ rl ∧
  boxK11Q rv rl * ηv + boxK12Q rv * ηl < ηv ∧
  boxK21Q rv rl * ηv + boxK22Q rv * ηl < ηl

instance (rv rl ηv ηl : ℚ) : Decidable (ChecksBoxRemainder rv rl ηv ηl) := by
  unfold ChecksBoxRemainder
  infer_instance

/-- **The certificate call** for the box `1/30 × 1/5` at the weight `(10, 7)`: one
`decide +kernel`. -/
theorem checks_box_remainder : ChecksBoxRemainder (1 / 30) (1 / 5) 10 7 := by decide +kernel

/-- The first contraction row of `ChecksBox` fails at every `rl ≥ 1/5`:
`z₁₁ + Z₁ + 2 max(sM, t) / 5 ≥ 1`, with the signs of the other entries of the row. -/
def ChecksRowOneFails : Prop :=
  1 ≤ z11Q + Z1eQ + 2 * max sMQ tQ * (1 / 5) ∧ 0 ≤ max sMQ tQ ∧ 0 ≤ smQ ∧ 0 ≤ nMvvQ

instance : Decidable ChecksRowOneFails := by
  unfold ChecksRowOneFails
  infer_instance

/-- **The certificate call** for the failing row: one `decide +kernel`. -/
theorem checks_row_one_fails : ChecksRowOneFails := by decide +kernel

end BoxChecks

section BoxTheorem

/-- **The one-radius inequality fails at every radius containing the box.** For `r ≥ 13/100`,
`p(r) = Z₂ r² − (1 − Z₀ − Z₁) r + Y ≥ 0` with the bounds `YsharpQ`, `Z0eQ`, `Z1eQ`, `Z2eQ` of the
one-radius certificate. -/
theorem not_generalRadiiPolynomial_neg_of_le {r : ℝ} (hr : 13 / 100 ≤ r) :
    ¬ generalRadiiPolynomial (YsharpQ : ℝ) (Z0eQ : ℝ) (Z1eQ : ℝ) (fun _ => (Z2eQ : ℝ)) r < 0 := by
  obtain ⟨hp, hd, hz⟩ := checks_one_radius
  have hp' := (Rat.cast_le (K := ℝ)).2 hp
  have hd' := (Rat.cast_le (K := ℝ)).2 hd
  have hz' := (Rat.cast_le (K := ℝ)).2 hz
  push_cast at hp' hd' hz'
  simp only [generalRadiiPolynomial, not_lt]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr), mul_nonneg hz' (mul_nonneg
    (sub_nonneg.2 hr) (sub_nonneg.2 hr))]

/-- The residual entries: both components of `G(ȳ)` are at most `YsharpQ`. -/
private theorem duff_eigenMap_ybar_le :
    ‖(eigenMap polyWeight_neg one_le_polyWeight polyRowBound duffEigen ybar).1‖ ≤ (YsharpQ : ℝ) ∧
      |(eigenMap polyWeight_neg one_le_polyWeight polyRowBound duffEigen ybar).2| ≤
        (YsharpQ : ℝ) :=
  ⟨(norm_fst_le _).trans duff_Y0_sharp_le,
    (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le _).trans duff_Y0_sharp_le)⟩

/-- **The eigenpair in the box `1/30 × 13/100`.** In the box `‖v − v̄‖ ≤ 1/30`,
`|λ − λ̄| ≤ 13/100` there is exactly one solution `(v, λ)` of (E1)
`μₙ vₙ − 2 (u* ⋆ v)ₙ − λ vₙ = 0` and (E2) `pairing v v = 1`. -/
theorem duffing_eigenpair_box :
    ∃! y, y ∈ Metric.closedBall ybar.1 (1 / 30 : ℝ) ×ˢ Metric.closedBall ybar.2 (13 / 100 : ℝ) ∧
      ((∀ n : ℤ, duffing (1/10) 4 n * coeff (y.1 : X) n
          - 2 * (coeff Certificate.xPoly ⋆ᵣ₊ coeff (y.1 : X)) n - (y.2 : ℂ) * coeff (y.1 : X) n =
              0) ∧
        pairing one_le_polyWeight (y.1 : X) (y.1 : X) = 1) := by
  obtain ⟨hrow, hcol, hsq, hR0, hC0, hz0, hpsiE, hz21, hMvv, hMvv0, hess, -⟩ := checks_Z0
  obtain ⟨hrowM, hcolM, hsqM, hRM0, hCM0, hsM0, hmv, hmv0, hpsi, hpsi0, -⟩ := checks_Z2
  obtain ⟨hi₁, hi₂, hc₁, hc₂⟩ := checks_box
  have hc : |duffEigen.c| = ((qabs cQ : ℚ) : ℝ) := by
    rw [qabs_eq, Rat.cast_abs]
    rfl
  have hessX : |1 + pairing one_le_polyWeight duffEigen.ψ (vbarR : X)| ≤ (essQ : ℝ) := by
    change |1 + pairing one_le_polyWeight psiX vbarX| ≤ _
    rw [pairing_psiX_vbarX]
    rw [qabs_eq] at hess
    exact_mod_cast hess
  simp only [boxK11Q, boxK12Q, boxK21Q, boxK22Q] at hi₁ hi₂ hc₁ hc₂
  have hi₁' := (Rat.cast_le (K := ℝ)).2 hi₁
  have hi₂' := (Rat.cast_le (K := ℝ)).2 hi₂
  have hc₁' := (Rat.cast_lt (K := ℝ)).2 hc₁
  have hc₂' := (Rat.cast_lt (K := ℝ)).2 hc₂
  push_cast at hi₁' hi₂' hc₁' hc₂'
  have h0 := existsUnique_eigenMap_eq_zero_box polyWeight_neg one_le_polyWeight polyRowBound
    duffEigen qbarX qbarX_mem_realSub vbarR headProj_vbarR (rv := 1 / 30) (rl := 13 / 100)
    (by norm_num) (by norm_num) duff_eigenMap_ybar_le.1 duff_eigenMap_ybar_le.2
    (fun x hx => norm_defect_le hR0 hC0 hz0 hrow hcol hsq x hx) (norm_MvOp_vbarX_le hMvv0 hMvv)
    (fun x _ => abs_pairing_defect_row_le hz21 hpsiE x) hessX duff_Z1_le
    (norm_MvOp_le_of hRM0 hCM0 hsM0 hrowM hcolM hsqM) norm_tailSymbol_duffEigen_le
    (norm_mvX_le hmv0 hmv) (norm_psiX_le hpsi0 hpsi)
    (by linarith) (by rw [hc]; linarith) (by linarith)
    (by rw [hc]; linarith)
  simpa only [duff_E1_iff, ybar] using existsUnique_eigen_of_existsUnique_eigenMap_eq_zero
    polyWeight_neg one_le_polyWeight polyRowBound duffEigen (duffing_ne_ofReal lbar_lt)
    headProj_mvX duffEigen_borderInj h0

/-- **The first contraction row of the derivative form fails for `rl ≥ 1/5`.** For every
`rv ≥ 0` and `rl ≥ 1/5`, the row `K₁₁ rv + K₁₂ rl < rv` of `existsUnique_eigenMap_eq_zero_box`
with the stored constants (`boxK11Q`, `boxK12Q`) is false; so is its invariance row
`YsharpQ + K₁₁ rv + K₁₂ rl ≤ rv`, which implies it. -/
theorem not_boxRow_one_of_le {rv rl : ℝ} (hrv : 0 ≤ rv) (hrl : 1 / 5 ≤ rl) :
    ¬ (((z11Q : ℝ) + Z1eQ + (max (sMQ : ℝ) tQ * rl + 2 * smQ * rv)) * rv +
      ((nMvvQ : ℝ) + max (sMQ : ℝ) tQ * rv) * rl < rv) := by
  obtain ⟨h1, hm, hsm, hn⟩ := checks_row_one_fails
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have hm' := (Rat.cast_le (K := ℝ)).2 hm
  have hsm' := (Rat.cast_le (K := ℝ)).2 hsm
  have hn' := (Rat.cast_le (K := ℝ)).2 hn
  push_cast at h1' hm' hsm' hn'
  rw [not_lt]
  nlinarith [mul_nonneg (mul_nonneg hm' (sub_nonneg.2 hrl)) hrv,
    mul_nonneg (mul_nonneg hsm' hrv) hrv, mul_nonneg hn' (le_trans (by norm_num) hrl),
    mul_nonneg (sub_nonneg.2 h1') hrv]

/-- **The eigenpair in the box `1/30 × 1/5`.** In the box `‖v − v̄‖ ≤ 1/30`, `|λ − λ̄| ≤ 1/5`
there is exactly one solution `(v, λ)` of (E1) `μₙ vₙ − 2 (u* ⋆ v)ₙ − λ vₙ = 0` and (E2)
`pairing v v = 1`, by the remainder form `existsUnique_eigenMap_eq_zero_box_remainder` at the
weight `(10, 7)`. The derivative form does not apply at these radii
(`not_boxRow_one_of_le`). -/
theorem duffing_eigenpair_box_remainder :
    ∃! y, y ∈ Metric.closedBall ybar.1 (1 / 30 : ℝ) ×ˢ Metric.closedBall ybar.2 (1 / 5 : ℝ) ∧
      ((∀ n : ℤ, duffing (1/10) 4 n * coeff (y.1 : X) n
          - 2 * (coeff Certificate.xPoly ⋆ᵣ₊ coeff (y.1 : X)) n - (y.2 : ℂ) * coeff (y.1 : X) n =
              0) ∧
        pairing one_le_polyWeight (y.1 : X) (y.1 : X) = 1) := by
  obtain ⟨hrow, hcol, hsq, hR0, hC0, hz0, hpsiE, hz21, hMvv, hMvv0, hess, -⟩ := checks_Z0
  obtain ⟨hrowM, hcolM, hsqM, hRM0, hCM0, hsM0, hmv, hmv0, hpsi, hpsi0, -⟩ := checks_Z2
  obtain ⟨hi₁, hi₂, hc₁, hc₂⟩ := checks_box_remainder
  have hc : |duffEigen.c| = ((qabs cQ : ℚ) : ℝ) := by
    rw [qabs_eq, Rat.cast_abs]
    rfl
  have hessX : |1 + pairing one_le_polyWeight duffEigen.ψ (vbarR : X)| ≤ (essQ : ℝ) := by
    change |1 + pairing one_le_polyWeight psiX vbarX| ≤ _
    rw [pairing_psiX_vbarX]
    rw [qabs_eq] at hess
    exact_mod_cast hess
  simp only [boxK11Q, boxK12Q, boxK21Q, boxK22Q] at hc₁ hc₂
  have hi₁' := (Rat.cast_le (K := ℝ)).2 hi₁
  have hi₂' := (Rat.cast_le (K := ℝ)).2 hi₂
  have hc₁' := (Rat.cast_lt (K := ℝ)).2 hc₁
  have hc₂' := (Rat.cast_lt (K := ℝ)).2 hc₂
  push_cast at hi₁' hi₂' hc₁' hc₂'
  have h0 := existsUnique_eigenMap_eq_zero_box_remainder polyWeight_neg one_le_polyWeight
    polyRowBound duffEigen qbarX qbarX_mem_realSub vbarR headProj_vbarR (rv := 1 / 30)
    (rl := 1 / 5) (ηv := 10) (ηl := 7)
    (by norm_num) (by norm_num) duff_eigenMap_ybar_le.1 duff_eigenMap_ybar_le.2
    (fun x hx => norm_defect_le hR0 hC0 hz0 hrow hcol hsq x hx) (norm_MvOp_vbarX_le hMvv0 hMvv)
    (fun x _ => abs_pairing_defect_row_le hz21 hpsiE x) hessX duff_Z1_le
    (norm_MvOp_le_of hRM0 hCM0 hsM0 hrowM hcolM hsqM) norm_tailSymbol_duffEigen_le
    (norm_mvX_le hmv0 hmv) (norm_psiX_le hpsi0 hpsi)
    (by linarith) (by rw [hc]; linarith) (by norm_num) (by norm_num) (by linarith)
    (by rw [hc]; linarith)
  simpa only [duff_E1_iff, ybar] using existsUnique_eigen_of_existsUnique_eigenMap_eq_zero
    polyWeight_neg one_le_polyWeight polyRowBound duffEigen (duffing_ne_ofReal lbar_lt)
    headProj_mvX duffEigen_borderInj h0

end BoxTheorem

end FourierDuffing.Polynomial.Eigenpair

end
