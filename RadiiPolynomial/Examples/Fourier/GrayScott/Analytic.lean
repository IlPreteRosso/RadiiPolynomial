import RadiiPolynomial.Examples.Fourier.GrayScott.Face

/-!
# Real classical solutions of the forced Gray–Scott equations

For each signed amplitude `|ε| ≤ 1 / 400`, the certified zero of the original coefficient
system in the physical ball is conjugate-symmetric. Its two absolutely convergent Fourier
series therefore define real `2π`-periodic profiles, twice differentiable and solving the
literal Gray–Scott equations everywhere. Uniqueness concerns all complex coefficient zeros
in the ball. The proof is the record's `SystemFourierLeafQ.exists_real_solution` at `leaf` on the
same witness, read through the bindings of `Face.lean`; the matrix form of its real system
becomes the two literal equations by `SystemFourierLeafQ.evalBanach_f` and
`realRealization_coeff_toX`.
-/

open scoped ENNReal NNReal DiscreteConvolution ComplexConjugate
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier
open RadiiPolynomial.Certification.Fourier.System (SystemFourierLeafQ realRealization_coeff_toX)

noncomputable section
namespace FourierGrayScott.Analytic

/-- The real Fourier profile of one of the two species. -/
def profile (a : V) (j : Fin 2) : ℝ → ℝ := realRealization (coeff (a j))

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
  obtain ⟨a, ha, hz, hu, -, hs, hsum, hp, hd, hd₂, hE⟩ :=
    leaf.exists_real_solution Certificate.checks Certificate.chunkChecks ε (Face.eps_le he)
  rw [Face.xBar_eq, Face.radius_eq] at ha hu
  refine ⟨a, ha, Face.rawF_eq ε a ▸ hz, fun b hb hbz => hu b hb ((Face.rawF_eq ε b).symm ▸ hbz),
    hs, hsum, hp, fun j => ⟨hd j, hd₂ j (by fin_cases j <;> rfl)⟩, fun t => ⟨?_, ?_⟩⟩
  · have e := hE 0 t
    rw [SystemFourierLeafQ.realRealization_g, realRealization_coeff_toX,
      realRealization_coeff_toX] at e
    simp [Fin.sum_univ_two, leaf, SystemFourierLeafQ.evalBanach_f, q, CompPoly.evalBanach] at e
    simp only [profile]
    linear_combination e
  · have e := hE 1 t
    rw [SystemFourierLeafQ.realRealization_g, realRealization_coeff_toX,
      realRealization_coeff_toX] at e
    simp [Fin.sum_univ_two, leaf, SystemFourierLeafQ.evalBanach_f, q, CompPoly.evalBanach] at e
    simp only [profile]
    linear_combination e

end FourierGrayScott.Analytic
end
