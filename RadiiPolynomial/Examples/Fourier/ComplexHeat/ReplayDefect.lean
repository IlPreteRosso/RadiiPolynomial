import RadiiPolynomial.Examples.Fourier.ComplexHeat.PackedHeat

/-!
Lift the integer convolution checks to the exact complex Taylor residual,
then restore the interval enclosures of the spectral constants.
-/

noncomputable section
open scoped Polynomial unitInterval
open Polynomial RadiiPolynomial.PackedPolynomial RadiiPolynomial.PackedPolynomial.Rectangular

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

private theorem shifted_sum {k : ℤ} (hk : k ∈ residualModes) (f g : ℤ → ℝ)
    (hf : ∀ j < -25, f j = 0) (hg : ∀ j ∉ endpointModes, g j = 0) :
    (∑ uv ∈ Finset.antidiagonal (k+50).toNat,
      f ((uv.1 : ℤ)-25) * g ((uv.2 : ℤ)-25)) =
      ∑ m ∈ endpointModes, f (k-m)*g m := by
  let n : ℕ := (k+50).toNat
  have hn : (n : ℤ) = k+50 := by
    simp only [residualModes, Finset.mem_Icc] at hk
    omega
  change (∑ uv ∈ Finset.antidiagonal n, f ((uv.1 : ℤ)-25) * g ((uv.2 : ℤ)-25)) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v : ℕ =>
    f ((u : ℤ)-25)*g ((v : ℤ)-25))]
  calc
    _ = ∑ m ∈ Finset.Icc (-25) (k+25), f (k-m)*g m := by
      apply Finset.sum_bij' (fun (u : ℕ) _ => k+25-(u : ℤ)) (fun (m : ℤ) _ => (k+25-m).toNat)
      · intro u hu
        simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      · intro u hu
        simp only [Finset.mem_range] at hu
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        omega
      · intro u hu
        simp only [Finset.mem_range] at hu
        rw [show k - (k + 25 - (u : ℤ)) = (u : ℤ)-25 by ring]
        rw [show ((n-u : ℕ) : ℤ)-25 = k+25-(u : ℤ) by omega]
    _ = ∑' m : ℤ, f (k-m)*g m := by
      symm
      apply tsum_eq_sum
      intro m hm
      by_cases hl : m < -25
      · rw [hg m (by simp only [endpointModes, Finset.mem_Icc]; omega), mul_zero]
      · have hu : k+25 < m := by
          simp only [Finset.mem_Icc] at hm
          omega
        rw [hf _ (by omega), zero_mul]
    _ = _ := tsum_eq_sum (fun m hm => by rw [hg m hm, mul_zero])

private def component (i j : ℕ) (k : ℤ) (b : Bool) : ℝ :=
  if b then (reconstructedCoeff i j k).im else (reconstructedCoeff i j k).re

private theorem component_zero_of_mode (i j : ℕ) (k : ℤ) (b : Bool) (hk : k ∉ endpointModes) :
    component i j k b = 0 := by
  have h : ¬ k.natAbs ≤ 25 := by
    simp only [endpointModes, Finset.mem_Icc] at hk
    omega
  cases b <;> simp [component, reconstructedCoeff, reconstructedPair, h]

private theorem component_shifted (i : ℕ) (hi : i < 256) (j k : ℕ) (b : Bool) :
    ((if j < 21 ∧ k < 51 then scaledComponent i j k b else 0 : ℤ) : ℝ) / (commonDyadic : ℝ) =
      component i j ((k : ℤ)-25) b := by
  by_cases hj : j < 21
  · by_cases hk : k < 51
    · have h := scaled_components_exact ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
      cases b
      · have hh := congrArg (fun q : ℚ => (q : ℝ)) h.1
        push_cast at hh
        simpa [component, reconstructedCoeff, hj, hk] using hh
      · have hh := congrArg (fun q : ℚ => (q : ℝ)) h.2
        push_cast at hh
        simpa [component, reconstructedCoeff, hj, hk] using hh
    · rw [ite_eq_right (fun h => hk h.2)]
      push_cast
      rw [zero_div]
      symm
      exact component_zero_of_mode i j _ b (by simp only [endpointModes, Finset.mem_Icc]; omega)
  · cases b <;> simp [component, reconstructedCoeff, reconstructedPair, hj]

private theorem inputProduct_scaled (i : ℕ) (hi : i < 256) (j : ℕ) (k : ℤ)
    (hk : k ∈ residualModes) (a b : Bool) :
    (((inputExpression i a).poly * (inputExpression i b).poly).coeff (101*j+(k+50).toNat) : ℝ) /
      (commonDyadic : ℝ)^2 =
      ∑ ij ∈ Finset.antidiagonal j, ∑ m ∈ endpointModes,
        component i ij.1 (k-m) a * component i ij.2 m b := by
  have hkp : (k+50).toNat < 101 := by
    simp only [residualModes, Finset.mem_Icc] at hk
    omega
  rw [inputExpression_eq_grid i a, inputExpression_eq_grid i b, grid_product (a := 50) (b := 50) (W := 101) (by decide) hkp]
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← shifted_sum hk (fun x => component i ij.1 x a) (fun x => component i ij.2 x b)
    (fun x hx => component_zero_of_mode _ _ _ _ (by simp only [endpointModes, Finset.mem_Icc]; omega))
    (fun x hx => component_zero_of_mode i ij.2 x b hx)]
  apply Finset.sum_congr rfl
  intro uv _
  rw [← component_shifted i hi ij.1 uv.1 a, ← component_shifted i hi ij.2 uv.2 b]
  split_ifs <;> push_cast <;> ring

private theorem quadratic_imaginary_polynomial (i : ℕ) :
    (quadraticExpression i true).poly = (inputExpression i false).poly*(inputExpression i true).poly +
      (inputExpression i true).poly*(inputExpression i false).poly := by
  simp only [quadraticExpression, ite_true, Expr.poly, map_ofNat]
  ring

private theorem quadratic_real_polynomial (i : ℕ) :
    (quadraticExpression i false).poly = (inputExpression i false).poly*(inputExpression i false).poly -
      (inputExpression i true).poly*(inputExpression i true).poly := by
  simp [quadraticExpression, subExpression_poly, Expr.poly]

theorem approxQuadratic_coeff (i : ℕ) (hi : i < 256) (j : ℕ) (hj : j < 41) (k : ℤ)
    (hk : k ∈ residualModes) : (quadraticPolynomial i k).coeff j =
      ⟨(outputCell (outputTable i false) j k : ℝ)/(commonDyadic : ℝ)^2,
        (outputCell (outputTable i true) j k : ℝ)/(commonDyadic : ℝ)^2⟩ := by
  have hkp : (k+50).toNat < 101 := by
    simp only [residualModes, Finset.mem_Icc] at hk
    omega
  apply Complex.ext
  · change ((quadraticPolynomial i k).coeff j).re =
      (outputCell (outputTable i false) j k : ℝ)/(commonDyadic : ℝ)^2
    rw [outputCell, coeff_quadratic_output i hi j _ hj hkp false, quadratic_real_polynomial,
      coeff_sub, Int.cast_sub, sub_div, inputProduct_scaled i hi j k hk, inputProduct_scaled i hi j k hk]
    rw [coeff_quadraticPolynomial]
    simp only [Complex.re_sum, Complex.mul_re, component, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := endpointModes), Finset.sum_comm (s := endpointModes)]
  · change ((quadraticPolynomial i k).coeff j).im =
      (outputCell (outputTable i true) j k : ℝ)/(commonDyadic : ℝ)^2
    rw [outputCell, coeff_quadratic_output i hi j _ hj hkp true, quadratic_imaginary_polynomial,
      coeff_add, Int.cast_add, add_div, inputProduct_scaled i hi j k hk, inputProduct_scaled i hi j k hk]
    rw [coeff_quadraticPolynomial]
    simp only [Complex.im_sum, Complex.mul_im, component, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := endpointModes), Finset.sum_comm (s := endpointModes)]

theorem approxResidual_coeff (i : ℕ) (hi : i < 256) (j : ℕ) (hj : j < 41)
    (k : ℤ) (hk : k ∈ residualModes) :
    (residualPolynomial laplaceHat (incrementHat i) i k).coeff j =
      pairEmbedding (rawResidualPair i j k (outputTable i false) (outputTable i true)) := by
  rw [coeff_residualPolynomial, approxQuadratic_coeff i hi j hj k hk]
  apply Complex.ext <;>
    simp [reconstructedCoeff, laplaceHat, incrementHat, rawResidualPair, pairEmbedding,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
    ring

private theorem approxResidual_norm (i : ℕ) (hi : i < 256) :
    ‖residualPath laplaceHat (incrementHat i) i‖ ≤
      ((rawResidualMajorant i (outputTable i false) (outputTable i true) : ℚ) : ℝ) := by
  refine (norm_residualPath_le laplaceHat (incrementHat i) i).trans ?_
  simp only [rawResidualMajorant, Rat.cast_sum, Rat.cast_add, Rat.cast_abs]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro j hj
  rw [approxResidual_coeff i hi j (Finset.mem_range.1 hj) k hk]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- All 256 polynomial defects satisfy the actual row bounds. -/
theorem reconstructedDefect_bound (i : ℕ) (hi : i < 256) :
    ‖reconstructedDefect i‖ ≤ ((replayRow i).defect : ℝ) := by
  have hcheck : rawResidualMajorant i (outputTable i false) (outputTable i true) + defectAllowance ≤
      (replayRow i).defect := packedScalar_checks ⟨i, hi⟩
  have hsum := Rat.cast_le (K := ℝ).2 hcheck
  rw [Rat.cast_add] at hsum
  let x : Segment State := reconstructedDefect i
  let y : Segment State := residualPath laplaceHat (incrementHat i) i
  have htri : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
    have h := norm_add_le (x-y) y
    rwa [sub_add_cancel] at h
  exact htri.trans ((add_le_add (residualPath_perturb i hi) (approxResidual_norm i hi)).trans
    (by simpa only [add_comm] using hsum))

theorem reconstructed_defect_input : ReconstructionBounds := ⟨reconstructedDefect_bound⟩

/-- The actual 256-step heat data certify both the trajectory endpoint and
its separation from the conjugate reflection in the physical profile. -/
theorem heat_endpoint_exists :
    ∃ U : ReplaySolution (replayInputOfBounds reconstructed_defect_input),
      ‖U.trajectory 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
      (1320987 / 1000 : ℝ) ≤ ‖U.trajectory 255 1 - conjReflection (U.trajectory 255 1)‖ ∧
      ∃ x : ℝ, (profile (U.trajectory 255 1) x).im ≠ 0 ∧
        profile (U.trajectory 255 1) x ≠ profile (conjReflection (U.trajectory 255 1)) x :=
  reconstructed_exact_endpoint reconstructed_defect_input

end RadiiPolynomial.Examples.Fourier.ComplexHeat
