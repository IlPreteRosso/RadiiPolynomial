import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Face
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

namespace ChaosSquareRoot.Analytic

/-- Evaluation at `t ∈ [-1, 1]` as a rational algebra map on the even Laurent algebra. -/
private def evaluation (t : ℝ) (ht : |t| ≤ 1) : EvenLaurent →ₐ[ℚ] ℝ where
  toRingHom := (l1Chebyshev.symmetricEvalCharacter (1 : PosReal) t ht).toAlgHom.toRingHom
  commutes' q :=
    (l1Chebyshev.symmetricEvalCharacter (1 : PosReal) t ht).toAlgHom.commutes (q : ℝ)

/-- The atom at index `1` evaluates to `2 t`. -/
private theorem eval_pos_atom (t : ℝ) : l1Chebyshev.eval
    (l1Chebyshev.single (ν := (1 : PosReal)) 1 1) t = 2 * t := by
  unfold l1Chebyshev.eval
  rw [l1Chebyshev.toSeq_single, ite_eq_right (by norm_num : (0 : ℤ) ≠ 1), tsum_eq_single 0]
  · norm_num [l1Chebyshev.toSeq_single, Polynomial.Chebyshev.T_one]
  · intro n hn
    rw [l1Chebyshev.toSeq_single, ite_eq_right (by omega), zero_mul]

/-- The atom at index `-1` evaluates to `0`. -/
private theorem eval_neg_atom (t : ℝ) : l1Chebyshev.eval
    (l1Chebyshev.single (ν := (1 : PosReal)) (-1) 1) t = 0 := by
  unfold l1Chebyshev.eval
  rw [l1Chebyshev.toSeq_single, ite_eq_right (by norm_num : (0 : ℤ) ≠ -1)]
  have h : (fun n : ℕ => l1Chebyshev.toSeq
      (l1Chebyshev.single (ν := (1 : PosReal)) (-1) 1) ((n + 1 : ℕ) : ℤ) *
        (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval t) = (fun _ => 0) := by
    funext n
    rw [l1Chebyshev.toSeq_single, ite_eq_right (by omega), zero_mul]
  rw [h, tsum_zero]
  ring

/-- Evaluation at `t` sends the even Laurent generator to `t`. -/
private theorem eval_generator (t : ℝ) (ht : |t| ≤ 1) :
    evaluation t ht evenGenerator = t := by
  change l1Chebyshev.eval (CrossGeometry.joukowskiGen (1 : PosReal)) t = t
  rw [CrossGeometry.joukowskiGen, l1Chebyshev.eval_smul, l1Chebyshev.eval_add _ _ ht,
    eval_pos_atom, eval_neg_atom]
  ring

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

/-- The monomial coefficients of the center polynomial. -/
private def monomialCoeffs : Fin 6 → ℝ :=
  ![11241206458007647/8000000000000000, -5538961854130187/8000000000000000,
    34948162359537/800000000000000, 1270319244247431/800000000000000,
    -177971192669109/1600000000000000, -11616941055298131/8000000000000000]

/-- The center polynomial in the monomial basis. -/
private theorem center_as_monomials (t : ℝ) :
    sourceCenter t = ∑ i : Fin 6, monomialCoeffs i * t ^ (i : ℕ) := by
  norm_num [sourceCenter, legendre, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul,
    Fin.sum_univ_succ, monomialCoeffs]
  ring

/-- The uniform mean of the center of Table 1 is its constant Legendre coefficient. -/
theorem table1_center_mean : uniformMean sourceCenter = 1.397466142483791 := by
  have hEq : (sourceCenter : ℝ → ℝ) = fun t => ∑ i : Fin 6, monomialCoeffs i * t ^ (i : ℕ) :=
    funext center_as_monomials
  rw [uniformMean, hEq, intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Fin.sum_univ_succ, monomialCoeffs]
  · intro i _
    exact (show Continuous (fun t : ℝ => monomialCoeffs i * t ^ (i : ℕ)) by
      fun_prop).intervalIntegrable _ _

/-- The center polynomial is continuous. -/
private theorem continuous_center : Continuous (sourceCenter : ℝ → ℝ) := by
  simp only [show (sourceCenter : ℝ → ℝ) = _ from funext center_as_monomials]
  fun_prop

/-- The input polynomial is continuous. -/
private theorem continuous_input : Continuous (sourceInput : ℝ → ℝ) := by
  have h : (sourceInput : ℝ → ℝ) = fun t => 2 - t - (63 * t^5 - 70 * t^3 + 15 * t) / 16 := by
    funext t
    norm_num [sourceInput, legendre, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
    ring
  rw [h]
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
