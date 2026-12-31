import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Face
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Certificate

/-!
# Square root of a polynomial chaos input: pointwise error and mean

Evaluation at `t ∈ [-1, 1]` is a character of the even Laurent algebra of norm at most one that
sends the generator to `t`. It carries the coefficient root of
`table1_positive_square_root_series_with_error` to the positive square root of the input.
The radial error bound `325500 / 4403747` controls the error from the center on the whole
interval and the error in the uniform mean. The original `0.074` enclosures of Breden
(arXiv:2203.02404, Proposition 2.16 and Remark 2.17) follow.
-/

open RadiiPolynomial
open ChaosSquareRoot.Face (table1_positive_square_root_series_with_error)
open scoped BigOperators

noncomputable section

open RadiiPolynomial.Legendre (evalRecurrence)

namespace ChaosSquareRoot.Analytic

/-- Evaluation at `t ∈ [-1, 1]` as a rational algebra map on the even Laurent algebra. -/
private def evaluation (t : ℝ) (ht : |t| ≤ 1) : EvenLaurent →ₐ[ℚ] ℝ where
  toRingHom := (l1Chebyshev.symmetricEvalCharacter (1 : PosReal) t ht).toAlgHom.toRingHom
  commutes' q :=
    (l1Chebyshev.symmetricEvalCharacter (1 : PosReal) t ht).toAlgHom.commutes (q : ℝ)

/-- The Joukowski generator represents the coordinate on the interval. -/
private theorem eval_generator (t : ℝ) (ht : |t| ≤ 1) :
    evaluation t ht evenGenerator = t :=
  CrossGeometry.symmetricEvalCharacter_joukowskiGenSymm 1 t ht

/-- Evaluation at `t ∈ [-1, 1]` is bounded by the norm. -/
private theorem eval_le (a : EvenLaurent) (t : ℝ) (ht : |t| ≤ 1) :
    |evaluation t ht a| ≤ ‖a‖ :=
  l1Chebyshev.abs_eval_le_norm_of_isSymmetric _ a.2 ht

/-- Evaluation of the center at `t` is the center polynomial at `t`. -/
private theorem real_center (t : ℝ) (ht : |t| ≤ 1) :
    evaluation t ht center = sourceCenter t := by
  rw [center, map_sourceCenter, eval_generator]

/-- Evaluation of the input at `t` is the input polynomial at `t`. -/
private theorem real_input (t : ℝ) (ht : |t| ≤ 1) :
    evaluation t ht input = sourceInput t := by
  rw [input, map_sourceInput, eval_generator]

/-- A square root of the input within `0.074` of the center evaluates to the positive
square root. -/
private theorem physical_root {x : EvenLaurent} (hx : x * x = input)
    (hn : ‖x - center‖ ≤ 0.074) {t : ℝ} (ht : |t| ≤ 1) :
    evaluation t ht x = Real.sqrt (sourceInput t) := by
  have hc := eval_le (center - centerConstantEven) t ht
  rw [map_sub, centerConstantEven, AlgHom.commutes] at hc
  change |evaluation t ht center - (centerConstant : ℝ)| ≤ _ at hc
  have hxc := eval_le (x - center) t ht
  rw [map_sub] at hxc
  have hpos : 0 ≤ evaluation t ht x := by
    have h1 := (abs_le.mp (hc.trans tailBound)).1
    have h2 := (abs_le.mp (hxc.trans hn)).1
    linarith [const_bound]
  have hsq := congrArg (evaluation t ht) hx
  rw [map_mul, real_input, ← pow_two] at hsq
  rw [← hsq, Real.sqrt_sq hpos]

/-- The radial coefficient error also bounds the pointwise error of the positive square
root on `[-1, 1]`. -/
theorem table1_uniform_square_root_enclosure_tight :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |Real.sqrt (sourceInput t) - sourceCenter t| ≤ 325500 / 4403747 := by
  obtain ⟨x, hb, hx, hn, _⟩ := table1_positive_square_root_series_with_error
  have hball : ‖x - center‖ ≤ 0.074 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hb
  intro t ht
  have ht' := abs_le.mpr ht
  rw [← physical_root hx hball ht', ← real_center t ht', ← map_sub]
  exact (eval_le _ t ht').trans hn

/-- On `[-1, 1]`, the positive square root of the input of Table 1 lies within `0.074` of the
center (Breden, arXiv:2203.02404, Proposition 2.16). -/
theorem table1_uniform_square_root_enclosure :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.sqrt (sourceInput t) - sourceCenter t| ≤ 0.074 := by
  intro t ht
  exact (table1_uniform_square_root_enclosure_tight t ht).trans (by norm_num)

/-- The mean of `f` for the uniform probability measure on `[-1, 1]`. -/
def uniformMean (f : ℝ → ℝ) : ℝ := (1/2) * ∫ t in (-1 : ℝ)..1, f t

/-- Orthogonality reads the mean directly from the printed Legendre row.
This differs from the constant of the same center in the Laurent basis. -/
theorem table1_center_mean : uniformMean sourceCenter = 1.397466142483791 := by
  let c := ChaosSquareRoot.Legendre.printedCenter
  have he : (∫ t in (-1 : ℝ)..1, sourceCenter t) =
      ∫ t in (-1 : ℝ)..1, ∑' n, evalRecurrence t n • c.coeff n := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [← ChaosSquareRoot.Legendre.evaluate_printedCenter t (abs_le.mpr ht),
      RadiiPolynomial.Legendre.Series.evaluate_apply]
    simp only [c, Algebra.algebraMap_self_apply, smul_eq_mul, mul_comm]
  rw [uniformMean, he, RadiiPolynomial.Legendre.integral_eq_two_smul _ c.summable_norm_coeff,
    smul_eq_mul, show c.coeff 0 = _ from ChaosSquareRoot.Legendre.printedCenter_coeff 0]
  norm_num [printedCenterCoeffs]

private theorem continuous_center : Continuous (sourceCenter : ℝ → ℝ) := by
  unfold sourceCenter
  simp only [evalRecurrence, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  fun_prop

/-- The input polynomial is continuous. -/
private theorem continuous_input : Continuous (sourceInput : ℝ → ℝ) := by
  unfold sourceInput
  simp only [evalRecurrence, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  fun_prop

/-- The radial error bounds the uniform mean's distance from the constant Legendre coefficient
of the center. -/
theorem table1_uniform_mean_enclosure_tight :
    |uniformMean (fun t => Real.sqrt (sourceInput t)) - 1.397466142483791| ≤
      325500 / 4403747 := by
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 : ℝ)) (b := 1) (C := (325500 / 4403747 : ℝ))
    (f := fun t => Real.sqrt (sourceInput t) - sourceCenter t)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have ht' := Set.uIoc_subset_uIcc ht
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht'
      exact table1_uniform_square_root_enclosure_tight t ht')
  have hs : IntervalIntegrable (fun t : ℝ => Real.sqrt (sourceInput t))
      MeasureTheory.volume (-1) 1 :=
    (Real.continuous_sqrt.comp continuous_input).intervalIntegrable (-1) 1
  have hc : IntervalIntegrable (sourceCenter : ℝ → ℝ) MeasureTheory.volume (-1) 1 :=
    continuous_center.intervalIntegrable (-1) 1
  rw [← table1_center_mean, uniformMean, uniformMean, ← mul_sub,
    ← intervalIntegral.integral_sub hs hc,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  rw [Real.norm_eq_abs] at hI
  norm_num at hI ⊢
  linarith

/-- The uniform mean of the square root of the input lies within `0.074` of the constant
Legendre coefficient of the center (Remark 2.17). -/
theorem table1_uniform_mean_enclosure :
    |uniformMean (fun t => Real.sqrt (sourceInput t)) - 1.397466142483791| ≤ 0.074 :=
  table1_uniform_mean_enclosure_tight.trans (by norm_num)

end ChaosSquareRoot.Analytic
