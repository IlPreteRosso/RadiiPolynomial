import RadiiPolynomial.Examples.IVP.Rotation.Taylor
import RadiiPolynomial.Examples.IVP.Rotation.Chebyshev

/-!
# The same rotation in physical time

The Taylor and Chebyshev certificates select roots in different coefficient
spaces. Compare their function realizations on `[0, 1/4]` using
`s = 8t - 1`, or equivalently `t = (s+1)/8`. The Taylor power series
converges uniformly up to the endpoint by its weighted ℓ¹ bound. This
allows the closed-interval comparison without strengthening the Taylor
ODE's open-interval derivative assertion.
-/

open RadiiPolynomial Set

namespace Rotation

private theorem taylor_continuousOn (a : XL1 Taylor.weight 2) :
    ContinuousOn (IVP.x_analytic a) (Icc (0 : ℝ) (1 / 4)) := by
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun t : ℝ => ∑' n, (a i).toSeq n * t ^ n) _
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
    (l1Weighted.summable_weighted (a i)) ?_
  intro n t ht
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) (abs_nonneg _)

private theorem reference_continuous : Continuous Taylor.reference := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- There are certified Taylor and one-sided Chebyshev roots for which the
actual trajectories agree on the whole common physical interval. The Taylor
endpoint follows from continuity of its weighted power series. -/
theorem certified_trajectories_agree :
    ∃ (a : XL1 Taylor.weight 2) (b : Chebyshev.OneSided),
      a ∈ Metric.closedBall Taylor.data.abar (1 / 10000 : ℝ) ∧
      Taylor.data.G (IVP.banachField Taylor.field) Taylor.initial a = 0 ∧
      (∀ i n, IVP.ivpCoeffs (IVP.banachField Taylor.field) Taylor.initial a i n = 0) ∧
      Chebyshev.Raw b ∧
      EqOn (IVP.x_analytic a) (fun t => Chebyshev.trajectory b (8 * t - 1))
        (Icc (0 : ℝ) (1 / 4)) := by
  obtain ⟨a, ha, hG, hrows, _, _, _, hTaylor⟩ := Taylor.certified_rotation
  obtain ⟨b, hb, _, _, _, hCheb⟩ := Chebyshev.certified_rotation
  have hinterior : EqOn (IVP.x_analytic a) Taylor.reference (Ico (0 : ℝ) (1 / 4)) := by
    intro t ht
    exact hTaylor ⟨by linarith [ht.1], ht.2⟩
  have hclosed := hinterior.of_subset_closure (taylor_continuousOn a)
    reference_continuous.continuousOn
    (fun _ h => ⟨h.1, h.2.le⟩) (by rw [closure_Ico (by norm_num)])
  refine ⟨a, b, ha, hG, hrows, hb, fun t ht => ?_⟩
  exact (hclosed ht).trans (hCheb t ht).symm

end Rotation
