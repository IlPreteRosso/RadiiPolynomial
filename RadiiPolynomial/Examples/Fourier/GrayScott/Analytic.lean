import RadiiPolynomial.Examples.Fourier.GrayScott.Face
import RadiiPolynomial.Applications.Fourier.SystemReality
import RadiiPolynomial.Applications.Fourier.SystemTransfer

/-!
# Real classical solutions of the forced Gray–Scott equations

For each signed amplitude `|ε| ≤ 1 / 400`, the certified zero of the original coefficient
system in the physical ball is conjugate-symmetric. Its two absolutely convergent Fourier
series therefore define real `2π`-periodic profiles, twice differentiable and solving the
literal Gray–Scott equations everywhere. Uniqueness concerns all complex coefficient zeros
in the ball.
-/

open scoped ENNReal NNReal DiscreteConvolution ComplexConjugate
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier

noncomputable section
namespace FourierGrayScott.Analytic

/-- The unit weight makes every species coefficient family absolutely summable. -/
private theorem summable_coeff (x : X) : Summable fun n => ‖coeff x n‖ :=
  summable_norm_coeff_one (c := 1) one_pos
    (fun n => by rw [WeightedScalar.fiberTrivialization_weight]; exact le_rfl) x

/-- The real Fourier profile of one of the two species. -/
def profile (a : V) (j : Fin 2) : ℝ → ℝ := realRealization (coeff (a j))

/-- The reaction–diffusion system has real zeroth-order matrix diag(-1 / 12, -1 / 8). -/
private def c₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 12), 0; 0, -(1 / 8)]

/-- The original species symbol has diffusion matrix one and no first-order term. -/
private theorem symbol_eq : μ = SystemTransfer.symbol2 (c₀.map Complex.ofReal)
    ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
  funext n
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [μ, σa, σb, SystemTransfer.symbol2_apply, c₀] <;> ring

/-- The original diagonal symbol is conjugate-symmetric. -/
private theorem symbol_conjSymmetric (n : ℤ) (i j : Fin 2) :
    μ (-n) i j = starRingEnd ℂ (μ n i j) := by
  fin_cases i <;> fin_cases j <;> simp [μ, σa, σb, map_ofNat]

/-- The cosine forcing coefficients are the signed amplitude times the cosine family. -/
private theorem coeff_cosForce (ε : ℝ) : coeff (cosForce ε) = (ε : ℂ) • cosCoeff := by
  funext n
  simp only [cosForce, coeff_add, coeff_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : n = 1 <;> by_cases hm1 : n = -1 <;>
    simp [cosCoeff, h1, hm1] <;> ring

/-- The first forcing contains the negative constant feed and signed cosine coefficients. -/
private theorem coeff_g_zero (ε : ℝ) :
    coeff (g ε 0) = -(Pi.single 0 (1 / 12 : ℂ) + (ε : ℂ) • cosCoeff) := by
  simp only [g, Matrix.cons_val_zero, coeff_neg, coeff_add, coeff_cosForce, coeff_single]

/-- The cosine forcing and feed have conjugate-symmetric coefficients for either sign of ε. -/
private theorem forcing_conjSymmetric (ε : ℝ) (i : Fin 2) (n : ℤ) :
    coeff (g ε i) (-n) = starRingEnd ℂ (coeff (g ε i) n) := by
  fin_cases i
  · change coeff (g ε 0) (-n) = starRingEnd ℂ (coeff (g ε 0) n)
    rw [coeff_g_zero]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_add, map_mul]
    by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> by_cases hm1 : n = -1 <;>
      simp [cosCoeff, neg_eq_iff_eq_neg, h0, h1, hm1, map_ofNat]
  · simp [g]

/-- The homogeneous centre is conjugate-symmetric. -/
private theorem centre_conjSymmetric (i : Fin 2) (n : ℤ) :
    coeff (xBar i) (-n) = starRingEnd ℂ (coeff (xBar i) n) := by
  fin_cases i <;> by_cases hn : n = 0 <;> simp [xBar, coeff_single, hn, map_ofNat]

/-- The first original forcing realizes the signed cosine and constant feed. -/
private theorem realization_forcing_zero (ε t : ℝ) :
    realization (coeff (g ε 0)) t = -(1 / 12) - (ε : ℂ) * (Real.cos t : ℂ) := by
  have hs : Summable fun n => ‖((ε : ℂ) • cosCoeff) n‖ := by
    rw [← coeff_cosForce ε]
    exact summable_coeff (cosForce ε)
  rw [coeff_g_zero, realization_neg, realization_add (summable_norm_single _ _) hs,
    realization_single, realization_smul, realization_cosCoeff]
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  ring

/-- The real forcing is the negative feed and signed real cosine. -/
private theorem real_forcing_zero (ε t : ℝ) :
    realRealization (coeff (g ε 0)) t = -(1 / 12) - ε * Real.cos t := by
  have hc : -(1 / 12 : ℂ) - (ε : ℂ) * (Real.cos t : ℂ) =
      ((-(1 / 12) - ε * Real.cos t : ℝ) : ℂ) := by push_cast; ring
  rw [realRealization, realization_forcing_zero, hc, Complex.ofReal_re]

/-- The second original forcing vanishes. -/
private theorem real_forcing_one (ε t : ℝ) : realRealization (coeff (g ε 1)) t = 0 := by
  simp [g, realRealization, realization]

/-- For the chosen uniform amplitude range `|ε| ≤ 1/400`, a unique coefficient zero in the
closed ball of radius `1/100` about `(¼ δ₀, ½ δ₀)`, for the maximum over the two species of the
unweighted complex `ℓ¹` norms, realizes two absolutely convergent real periodic Fourier
profiles. They are twice differentiable and solve the literal forced Gray–Scott equations.
Uniqueness is among all complex coefficient zeros in this ball. -/
theorem exists_periodic_solution (ε : ℝ) (he : |ε| ≤ 1 / 400) :
    ∃ a : V, a ∈ closedBall xBar radius ∧ raw ε a = 0 ∧
      (∀ b ∈ closedBall xBar radius, raw ε b = 0 → b = a) ∧
      (∀ j, Summable fun n => ‖coeff (a j) n‖) ∧
      (∀ j (t : ℝ), HasSum (fun n : ℤ => coeff (a j) n * Complex.exp (n * t * Complex.I))
        ((profile a j t : ℝ) : ℂ)) ∧
      (∀ j, Function.Periodic (profile a j) (2 * Real.pi)) ∧
      (∀ j, Differentiable ℝ (profile a j) ∧ Differentiable ℝ (deriv (profile a j))) ∧
      ∀ t : ℝ,
        deriv (deriv (profile a 0)) t - profile a 0 t * profile a 1 t ^ 2 +
          (1 - profile a 0 t) / 12 + ε * Real.cos t = 0 ∧
        deriv (deriv (profile a 1)) t + profile a 0 t * profile a 1 t ^ 2 -
          profile a 1 t / 8 = 0 := by
  obtain ⟨a, ⟨ha, hz⟩, hu⟩ := Face.existsUnique_original ε he
  have hs : ∀ j, Summable fun n => ‖coeff (a j) n‖ := fun j => summable_coeff (a j)
  have hg : ∀ j, Summable fun n => ‖coeff (g ε j) n‖ := fun j => summable_coeff (g ε j)
  have hsym := PolynomialSystem.conjSymmetric_of_unique_rawF (fun _ => rfl)
    μ f (g ε) xBar a radius symbol_conjSymmetric (forcing_conjSymmetric ε)
    centre_conjSymmetric (fun b hb hbz => hu b ⟨hb, hbz⟩) ha hz
  have hzero : PolynomialSystem.rawF
      (SystemTransfer.symbol2 (c₀.map Complex.ofReal)
        ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)) f (g ε) a = 0 := by
    rw [← symbol_eq]
    exact hz
  obtain ⟨hp, hd, hEq⟩ := SystemTransfer.system_transfer_real c₀ 0 1 (by simp) f hs hg hsym
    (fun l n => congrFun (congrFun hzero l) n)
  refine ⟨a, ha, hz, fun b hb hbz => hu b ⟨hb, hbz⟩, hs, ?_, hp, hd, fun t => ⟨?_, ?_⟩⟩
  · intro j t
    rw [profile, ofReal_realRealization (hsym j) t]
    exact hasSum_realization (hs j) t
  · have e := hEq 0 t
    simp [Fin.sum_univ_two, c₀, f, q, CompPoly.evalBanach, real_forcing_zero] at e
    simp only [profile]
    linear_combination e
  · have e := hEq 1 t
    simp [Fin.sum_univ_two, c₀, f, q, CompPoly.evalBanach, real_forcing_one] at e
    simp only [profile]
    linear_combination e

end FourierGrayScott.Analytic
end
