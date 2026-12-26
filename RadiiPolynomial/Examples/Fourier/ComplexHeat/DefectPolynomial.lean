import RadiiPolynomial.Examples.Fourier.ComplexHeat.TrajectoryData
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative

/-!
For each signed spatial mode, the finite Taylor data give a univariate polynomial
in normalized time. Multiplication, derivative and residual are performed on
these polynomials before estimating their sums of coefficients.
-/

noncomputable section
open RadiiPolynomial.WeightedLp Polynomial
open scoped Polynomial unitInterval

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

def residualModes : Finset ℤ := Finset.Icc (-50) 50

private theorem reconstructedCoeff_outside_degree (i j : ℕ) (k : ℤ) (hj : 21 ≤ j) :
    reconstructedCoeff i j k = 0 := by
  apply Complex.ext <;> simp [reconstructedCoeff, reconstructedPair, not_lt_of_ge hj]

private theorem reconstructedCoeff_outside_modes (i j : ℕ) (k : ℤ) (hk : k ∉ endpointModes) :
    reconstructedCoeff i j k = 0 := by
  have h : ¬k.natAbs ≤ 25 := by
    intro h
    exact hk (Finset.mem_Icc.mpr (by omega))
  apply Complex.ext <;> simp [reconstructedCoeff, reconstructedPair, h]

/-- The normalized time polynomial for one signed spatial mode. -/
def timePolynomial (i : ℕ) (k : ℤ) : ℂ[X] :=
  ∑ j ∈ Finset.range 21, monomial j (reconstructedCoeff i j k)

theorem coeff_timePolynomial (i : ℕ) (k : ℤ) (j : ℕ) :
    (timePolynomial i k).coeff j = reconstructedCoeff i j k := by
  simp only [timePolynomial, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq]
  by_cases hj : j ∈ Finset.range 21
  · simp [hj]
  · have h := reconstructedCoeff_outside_degree i j k (by
      simp only [Finset.mem_range] at hj
      omega)
    simp [hj, h]

theorem timePolynomial_outside_modes (i : ℕ) (k : ℤ) (hk : k ∉ endpointModes) :
    timePolynomial i k = 0 := by
  ext j
  simp [coeff_timePolynomial, reconstructedCoeff_outside_modes i j k hk]

private theorem degree_timePolynomial (i : ℕ) (k : ℤ) :
    (timePolynomial i k).natDegree ≤ 20 :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_timePolynomial]
    exact reconstructedCoeff_outside_degree i j k (by omega)

private theorem coeff_spatialVector (w : ℤ → ℂ) (i j : ℕ) (k : ℤ) :
    coeff (spatialVector w i j) k = w k * reconstructedCoeff i j k := by
  rw [spatialVector, coeff_sum_single]
  by_cases hk : k ∈ endpointModes
  · simp [hk]
  · simp [hk, reconstructedCoeff_outside_modes i j k hk]

theorem coeff_polyFun (w : ℤ → ℂ) (i : ℕ) (t : ℝ) (k : ℤ) :
    coeff (polyFun w i t) k = w k * (timePolynomial i k).eval (t : ℂ) := by
  simp only [polyFun, timePolynomial, WeightedLp.coeff_sum, WeightedLp.coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_spatialVector, eval_finsetSum, eval_monomial, Finset.mul_sum, timeMonomial]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_slope (i : ℕ) (t : ℝ) (k : ℤ) :
    coeff (slope i t) k = (derivative (timePolynomial i k)).eval (t : ℂ) := by
  simp only [slope, timePolynomial, map_sum, WeightedLp.coeff_sum, WeightedLp.coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_spatialVector, eval_finsetSum, derivative_monomial, eval_monomial, timeMonomialDeriv,
    one_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The physical quadratic convolution with its spatial support kept explicit. -/
def quadraticPolynomial (i : ℕ) (k : ℤ) : ℂ[X] :=
  ∑ m ∈ endpointModes, timePolynomial i (k - m) * timePolynomial i m

theorem coeff_quadraticPolynomial (i : ℕ) (k : ℤ) (j : ℕ) :
    (quadraticPolynomial i k).coeff j =
      ∑ m ∈ endpointModes, ∑ q ∈ Finset.antidiagonal j,
        reconstructedCoeff i q.1 (k-m) * reconstructedCoeff i q.2 m := by
  simp [quadraticPolynomial, coeff_mul, coeff_timePolynomial]

private theorem degree_quadraticPolynomial (i : ℕ) (k : ℤ) :
    (quadraticPolynomial i k).natDegree ≤ 40 := by
  unfold quadraticPolynomial
  apply natDegree_sum_le_of_forall_le
  intro m _
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_timePolynomial i _) (degree_timePolynomial i _))

private theorem quadraticPolynomial_outside (i : ℕ) (k : ℤ) (hk : k ∉ residualModes) :
    quadraticPolynomial i k = 0 := by
  unfold quadraticPolynomial
  apply Finset.sum_eq_zero
  intro m hm
  have hkm : k - m ∉ endpointModes := by
    simp only [endpointModes, residualModes, Finset.mem_Icc] at hm hk ⊢
    omega
  rw [timePolynomial_outside_modes i (k-m) hkm, zero_mul]

/-- The coefficient residual with chosen multiplier and complex time increment. -/
def residualPolynomial (l : ℤ → ℝ) (z : ℂ) (i : ℕ) (k : ℤ) : ℂ[X] :=
  derivative (timePolynomial i k) -
    C z * (C (l k : ℂ) * timePolynomial i k + quadraticPolynomial i k)

theorem coeff_residualPolynomial (l : ℤ → ℝ) (z : ℂ) (i : ℕ) (k : ℤ) (j : ℕ) :
    (residualPolynomial l z i k).coeff j =
      reconstructedCoeff i (j+1) k * (j+1 : ℕ) -
      z * ((l k : ℂ) * reconstructedCoeff i j k + (quadraticPolynomial i k).coeff j) := by
  simp [residualPolynomial, coeff_derivative, coeff_timePolynomial]

theorem residualPolynomial_outside (l : ℤ → ℝ) (z : ℂ) (i : ℕ) (k : ℤ) (hk : k ∉ residualModes) :
    residualPolynomial l z i k = 0 := by
  have hk' : k ∉ endpointModes := by
    simp only [endpointModes, residualModes, Finset.mem_Icc] at hk ⊢
    omega
  simp [residualPolynomial, timePolynomial_outside_modes i k hk', quadraticPolynomial_outside i k hk]

theorem degree_residualPolynomial (l : ℤ → ℝ) (z : ℂ) (i : ℕ) (k : ℤ) :
    (residualPolynomial l z i k).natDegree ≤ 40 := by
  unfold residualPolynomial
  refine (natDegree_sub_le_of_le (m := 40) (n := 40) ?_ ?_).trans (by simp)
  · exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans ((degree_timePolynomial i k).trans (by decide))
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_add_le_of_le (m := 40) (n := 40) ?_ ?_).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans ((degree_timePolynomial i k).trans (by decide))
    · exact degree_quadraticPolynomial i k

/-- Same polynomial defect evaluated on the trajectory, with selected spectral constants. -/
def residualPath (l : ℤ → ℝ) (z : ℂ) (i : ℕ) : Segment State :=
  (⟨fun t => slope i t, (continuous_slope i).comp continuous_subtypeVal⟩ : Segment State) -
    z • (⟨fun t => polyFun (fun k => l k) i t, (continuous_polyFun _ _).comp continuous_subtypeVal⟩ : Segment State) -
    quadraticPath (heatBilinear z) (reconstructedCenter i)

theorem coeff_residualPath (l : ℤ → ℝ) (z : ℂ) (i : ℕ) (t : I) (k : ℤ) :
    coeff (residualPath l z i t) k = (residualPolynomial l z i k).eval ((t : ℝ) : ℂ) := by
  change coeff
    (slope i t - z • polyFun (fun k => l k) i t -
      heatBilinear z (polyFun (fun _ => 1) i t) (polyFun (fun _ => 1) i t)) k = _
  simp only [WeightedLp.coeff_sub, Pi.sub_apply, WeightedLp.coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_slope, coeff_polyFun, coeff_heatBilinear, one_mul, residualPolynomial, eval_sub, eval_mul,
    eval_C, eval_add, quadraticPolynomial, eval_finsetSum]
  rw [tsum_eq_sum (s := endpointModes) (fun m hm => by simp [timePolynomial_outside_modes i m hm])]
  ring

/-- A finite coefficient bound suffices for the full trajectory sup norm. -/
theorem norm_residualPath_le (l : ℤ → ℝ) (z : ℂ) (i : ℕ) :
    ‖residualPath l z i‖ ≤
      ∑ k ∈ residualModes, ∑ j ∈ Finset.range 41, ‖(residualPolynomial l z i k).coeff j‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [state_norm_eq, tsum_eq_sum (s := residualModes) (fun k hk => by
    rw [coeff_residualPath, residualPolynomial_outside l z i k hk, eval_zero, norm_zero])]
  apply Finset.sum_le_sum
  intro k _
  have hdeg : (residualPolynomial l z i k).natDegree < 41 :=
    Nat.lt_succ_of_le (degree_residualPolynomial l z i k)
  rw [coeff_residualPath, eval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  have ht := pow_le_one₀ t.property.1 t.property.2 (n := j)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht
    (norm_nonneg ((residualPolynomial l z i k).coeff j))

end RadiiPolynomial.Examples.Fourier.ComplexHeat
