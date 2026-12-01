import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicHead

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators Matrix
noncomputable section

theorem mass_ratio_le_two (i j : ℕ) : modeMass i / modeMass j ≤ 2 := by
  have hu : modeMass i ≤ 2 := by unfold modeMass; split <;> norm_num
  have hl : 1 ≤ modeMass j := by unfold modeMass; split <;> norm_num
  exact (div_le_iff₀ (modeMass_pos _)).mpr (by linarith)

theorem finite_defect_from_raw (m : GraphModel) (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) (r : ℝ) (hr : 0≤r)
    (hall : ∀ i j, |rawResidual m p B i j| ≤ r) :
    finiteDefect m p B ≤ 2*(p.order+1)*r := by
  have hr' : (0:ℝ)≤2*(p.order+1)*r := by positivity
  apply (finiteDefect_le_frobenius _ _ _).trans
  apply (Real.sqrt_le_left hr').mpr
  unfold frobeniusSq
  have h (i j : Fin (p.order+1)) :
      ((1-normalizedMatrix B * finiteReference m p) i j)^2 ≤ (2*r)^2 := by
    rw [← sq_abs ((1-normalizedMatrix B * finiteReference m p) i j),signed_entry,abs_mul,
      abs_of_pos (div_pos (modeMass_pos _) (modeMass_pos _))]
    apply pow_le_pow_left₀ (mul_nonneg (div_pos (modeMass_pos _) (modeMass_pos _)).le (abs_nonneg _))
    exact mul_le_mul (mass_ratio_le_two _ _) (hall _ _) (abs_nonneg _) (by norm_num)
  calc
    _ ≤ ∑ i : Fin (p.order+1), ∑ j : Fin (p.order+1), (2*r)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp;ring

end
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
