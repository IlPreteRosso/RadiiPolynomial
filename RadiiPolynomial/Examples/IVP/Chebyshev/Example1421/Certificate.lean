import RadiiPolynomial.Examples.IVP.Chebyshev.Example1421.Algebra
import RadiiPolynomial.Applications.IVP.Chebyshev.Uniqueness
import RadiiPolynomial.Certification.IVP.Chebyshev.Generated
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.EvaluationBounds

/-!
# Example 14.2.1 — Certificate (complete)

The weight-two logistic example with head `0..40`. The centre, the return table `A_col` and the
bound `Z₀_bound` of the finite defect are stored data. The comparison columns `DF_col` are computed
from the field and the centre, and `ChebCertQ.ofHead` computes the other bounds and the radius. One
kernel decision (`accepted`) checks that the computed certificate is accepted. The defect clause is
a second one and uses the grid at denominator `10 ^ 60`.

The computed radius is smaller than the radius `r_minus = 10⁻⁶` of the statements below. The
certified zero lies in the larger ball. It is the only zero there, because the raw rows have at most
one solution in the whole weighted space (`existsUnique_of_le`, `coeff_unique_of_compPoly`).
-/

open scoped BigOperators Topology NNReal ENNReal
open Metric Set Filter ContinuousLinearMap RadiiPolynomial ChebyshevIVP Example1421

noncomputable section

namespace Example1421.Cert

/-! ## The computed certificate and its kernel checks -/

section Kernel

open RadiiPolynomial.Certification.Rational

/-- The certificate computed from the head `numerics` and the bound of the finite defect. -/
def cert : ChebCertQ L := .ofHead numerics f_cpoly p_q Z₀_bound

private theorem k_Z₀ : numerics.ChecksZ₀By .grid (10 ^ 60) Z₀_bound := by
  decide +kernel

/-- The computed certificate is accepted, its radius is at most `r_minus`, and its bound of the
centre is at most `39/50`. -/
theorem accepted : cert.Accepts ∧ cert.r₀ ≤ r_minus ∧ cert.centreCap ≤ 39 / 50 := by
  decide +kernel

/-- The kernel-scale obligations of the computed certificate, with the computed leakage cap. -/
theorem checksK : cert.ChecksK .grid (10 ^ 60)
    (leakageCap (Cached.rows f_cpoly numerics.abar_Q) numerics f_cpoly) numerics f_cpoly p_q :=
  checksK_ofHead numerics f_cpoly p_q data.toAtWeight.ν_q_pos k_Z₀ accepted.1

end Kernel

local notation "ābar" => ChebyshevIVP.ChebyshevData.abar data

/-! ## Physical enclosure from the checked centre -/

/-- The checked component caps bound the stored centre. -/
lemma abar_norm_le : ‖ābar‖ ≤ ((39/50 : ℚ) : ℝ) :=
  (data.norm_abar_le_of_checksCentre cert checksK.centre).trans
    (Rat.cast_le.mpr accepted.2.2)

/-- The same caps enclose the physical value of any state in the ball of radius `r_minus`. -/
theorem abs_eval_le_of_mem_ball {a : XCheb ν_val L} {t : ℝ}
    (ha : a ∈ Metric.closedBall ābar (r_minus : ℝ)) (ht : |t| ≤ 1) (i : Fin L) :
    |l1Chebyshev.eval (a i) t| ≤ ((39/50 : ℚ) : ℝ) + (r_minus : ℝ) := by
  simpa only [one_mul] using data.abs_eval_le_of_mem_abar_ball_of_Q ht
    (RadiiPolynomial.l1Chebyshev.norm_evalAtCLM_le_of_two_le two_le_ν_val t ht) ha i
    ((checksK.centre i).trans ((cert.le_centreCap i).trans accepted.2.2))

/-! ## The main theorem -/

/-- The checked map and its detector use the same finite data and margin. -/
private theorem validated :
    (∃! a ∈ Metric.closedBall data.abar (cert.r₀ : ℝ), data.G (banachField f_cpoly) p₀ a = 0) ∧
      finiteBlockMatrixNorm ν_val data.defect.finBlock < 1 :=
  data.certifyK f_cpoly p_q cert _ .grid (10 ^ 60) checksK

/-- Unique zero of the returned map on the prescribed coefficient ball. The certificate gives the
zero in its own smaller ball, and uniqueness holds in the whole space. -/
theorem main_theorem :
    ∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), data.G (banachField f_cpoly) p₀ a = 0 :=
  existsUnique_of_le data f_cpoly p₀ validated (Rat.cast_le.2 accepted.2.1)

/-- The same checks certify the detector for the raw recurrence. -/
theorem finite_defect_lt_one : finiteBlockMatrixNorm ν_val data.defect.finBlock < 1 := by
  with_reducible exact validated.2

end Example1421.Cert
