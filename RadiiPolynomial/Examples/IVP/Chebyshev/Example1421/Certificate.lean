import RadiiPolynomial.Examples.IVP.Chebyshev.Example1421.Algebra
import RadiiPolynomial.Certification.IVP.Chebyshev
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.EvaluationBounds

/-!
# Example 14.2.1 — Certificate (complete)

The weight-two logistic example with head `0..40` uses `checksK` to collect
the exact rational checks of `ChebCertQ.ChecksK` on the stored data. The finite
defect uses the grid clause at denominator `10 ^ 60`. The theorem `checks_of_checksK`
reduces it to the exact clause by `Certification.Rational.defectBy_sound`, and
`certify` applies `IVP.HeadData.Z₀_sound`. Separate column and far-tail
checks bound the leakage. The checked centre, derivative, and inverse bounds
supply the remaining estimates at radius `10⁻⁶`.

`ChebyshevData.certifyK` turns those checks into the returned root and the strict
finite defect used to detect the raw rows. The checks use `decide +kernel`.
-/

open scoped BigOperators Topology NNReal ENNReal
open Metric Set Filter ContinuousLinearMap RadiiPolynomial ChebyshevIVP Example1421

noncomputable section

namespace Example1421.Cert

/-! ## The certificate and its kernel checks

The numbers are those of `Numbers.lean` (`Y₀, Z₀, Z₁, Z₂, r₋`) plus the overrides
`‖S(ā)‖ ≤ 39/50`, `K = K_bound`, `ε = eps_bound`, `‖TC‖ ≤ 7/4`, `B = 8`. Each conjunct of
`ChebCertQ.ChecksK` is its own `decide +kernel` lemma, stated on the stored data (`data`'s
fields by `rfl`). The `ε` columns are split at the stored block edge (`mn < 41`: the residual
columns vanish, `DF` being the exact Jacobian; `41 ≤ mn ≤ 82`: the Jacobian's high-mode tail).
`Z₀` uses the grid slot of `DefectBy` at denominator `10 ^ 60`. -/

section Kernel

open RadiiPolynomial.Certification.Rational

/-- The certificate numbers. -/
def cert : ChebCertQ L where
  Y₀ := Y₀_bound
  Z₀ := Z₀_bound
  Z₁ := Z₁_bound
  Z₂ := Z₂_bound
  r₀ := r_minus
  R := fun _ => 39 / 50
  K := K_bound
  ε := eps_bound
  C := 7 / 4
  B := 8

/-- Per-block leakage bounds `E l j`, the datum of `ChebCertQ.ChecksK` (one block,
`E = eps_bound`). -/
def E : Fin L → Fin L → ℚ := fun _ _ => eps_bound

/-- The stored candidate as a component family (`data.abar_Q` by `rfl`). -/
private abbrev abarQ := numerics.abar_Q

private theorem k_Z₀ : numerics.ChecksZ₀By .grid (10 ^ 60) cert.Z₀ := by
  decide +kernel

private theorem k_Y₀ : ∀ l, Y₀Q N A_col abarQ ν_q f_cpoly p_q l ≤ cert.Y₀ := by
  decide +kernel

private theorem k_R : ∀ i, SnormQ N abarQ ν_q i ≤ cert.R i := by
  decide +kernel

private theorem k_K : ∀ l, MvPolyBridge.CompPoly.Chebyshev.derivativeBound (f_cpoly l) cert.R ≤ cert.K := by
  decide +kernel

private theorem k_Mfar : Mfar N f_cpoly abarQ + 1 = 41 + 42 := by
  decide +kernel

/-- `ε` columns inside the stored block (`mn ≤ 40`). -/
private theorem k_eps_lo : ∀ l j, ∀ mn < 41,
    colNormS N A_col DF_col abarQ ν_q f_cpoly l j mn ≤ E l j * ν_q ^ mn := by
  decide +kernel

/-- `ε` columns beyond the stored block (`41 ≤ mn ≤ 82 = Mfar`). -/
private theorem k_eps_hi : ∀ l j, ∀ t < 42,
    colNormS N A_col DF_col abarQ ν_q f_cpoly l j (41 + t) ≤ E l j * ν_q ^ (41 + t) := by
  decide +kernel

private theorem k_far : ∀ l j, rowA0Q N A_col ν_q l j ≤ E l j * ν_q ^ (Mfar N f_cpoly abarQ + 1) := by
  decide +kernel

private theorem k_E : ∀ l, ∑ j, E l j ≤ cert.ε := by
  decide +kernel

private theorem k_Z₁ : cert.ε + ν_q / ((N : ℚ) + 1) * cert.K ≤ cert.Z₁ := by
  decide +kernel

private theorem k_TC : TCnormF N A_col ν_q ≤ cert.C := by
  decide +kernel

private theorem k_B : ∀ l, 2 * MvPolyBridge.CompPoly.Chebyshev.derivativeLipschitzBound (f_cpoly l)
    (fun i => cert.R i + 2 * cert.r₀) ≤ cert.B := by
  decide +kernel

private theorem k_Z₂ : cert.C * cert.B ≤ cert.Z₂ := by
  decide +kernel

private theorem k_r₀ : 0 < cert.r₀ := by
  decide +kernel

private theorem k_rad : cert.Z₂ * cert.r₀ ^ 2 - (1 - cert.Z₀ - cert.Z₁) * cert.r₀ + cert.Y₀ < 0 := by
  decide +kernel

/-- The kernel-scale obligations, assembled from the per-conjunct lemmas (stored data). -/
theorem checksK : cert.ChecksK .grid (10 ^ 60) E numerics f_cpoly p_q :=
  ⟨k_Z₀, k_Y₀, k_R, k_K,
    fun l j mn hmn => by
      have hmn' : mn < 41 + 42 := k_Mfar ▸ hmn
      exact (lt_or_ge mn 41).elim (k_eps_lo l j mn) fun hm => by
        change colNormS N A_col DF_col abarQ ν_q f_cpoly l j mn ≤ E l j * ν_q ^ mn
        simpa [Nat.add_sub_of_le hm] using k_eps_hi l j (mn - 41) (by omega),
    k_far, k_E, k_Z₁, k_TC, k_B, k_Z₂, k_r₀, k_rad⟩

end Kernel

local notation "ābar" => ChebyshevIVP.ChebyshevData.abar data

/-! ## Physical enclosure from the checked centre -/

/-- The checked component caps bound the stored centre. -/
lemma abar_norm_le : ‖ābar‖ ≤ ((39/50 : ℚ) : ℝ) :=
  (data.norm_abar_le_of_checksCentre cert checksK.centre).trans
    (Rat.cast_le.mpr (by decide +kernel))

/-- The same caps enclose the physical value of any state in the certified ball. -/
theorem abs_eval_le_of_mem_ball {a : XCheb ν_val L} {t : ℝ}
    (ha : a ∈ Metric.closedBall ābar (r_minus : ℝ)) (ht : |t| ≤ 1) (i : Fin L) :
    |l1Chebyshev.eval (a i) t| ≤ ((39/50 : ℚ) : ℝ) + (r_minus : ℝ) := by
  simpa [cert] using data.abs_eval_le_of_checksCentre cert checksK.centre ht
    (RadiiPolynomial.l1Chebyshev.norm_evalAtCLM_le_of_two_le two_le_ν_val t ht) ha i

/-! ## The main theorem -/

/-- The checked map and its detector use the same finite data and margin. -/
private theorem validated :
    (∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), data.G (banachField f_cpoly) p₀ a = 0) ∧
      finiteBlockMatrixNorm ν_val data.defect.finBlock < 1 :=
  data.certifyK f_cpoly p_q cert E .grid (10 ^ 60) checksK

/-- Unique zero of the returned map on the prescribed coefficient ball. -/
theorem main_theorem :
    ∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), data.G (banachField f_cpoly) p₀ a = 0 :=
  validated.1

/-- The same checks certify the detector for the raw recurrence. -/
theorem finite_defect_lt_one : finiteBlockMatrixNorm ν_val data.defect.finBlock < 1 := by
  with_reducible exact validated.2

end Example1421.Cert
