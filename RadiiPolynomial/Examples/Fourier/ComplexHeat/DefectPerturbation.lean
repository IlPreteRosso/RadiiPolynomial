import RadiiPolynomial.Examples.Fourier.ComplexHeat.DefectPolynomial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Twenty-digit rational enclosures of the spatial factor and the contour phase
suffice for a perturbation budget of (10^{-16}) in the whole trajectory norm.
-/

noncomputable section
open RadiiPolynomial.WeightedLp
open scoped unitInterval

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

def piHat : ℚ := 314159265358979323846 / 10^20

def sqrtThreeHat : ℚ := 173205080756887729352 / 10^20

def laplaceHatQ (k : ℤ) : ℚ := -(2*piHat)^2 * (k : ℚ)^2

def phaseHatQ (i : ℕ) : ℚ × ℚ :=
  (replayLength / 2,
    if i < 128 then replayLength / 2 * sqrtThreeHat else -(replayLength / 2 * sqrtThreeHat))

def laplaceHat (k : ℤ) : ℝ := (laplaceHatQ k : ℝ)

def incrementHat (i : ℕ) : ℂ := pairEmbedding (phaseHatQ i)

def defectAllowance : ℚ := 1 / 10^16

theorem abs_pi_error : |Real.pi - (piHat : ℝ)| ≤ (1 : ℝ) / 10^20 := by
  have hlo : (piHat : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20.le
    convert h using 1
    norm_num [piHat]
  rw [abs_of_nonneg (sub_nonneg.2 hlo)]
  have h := Real.pi_lt_d20
  norm_num [piHat]
  linarith

private theorem sqrtThree_error :
    0 ≤ Real.sqrt 3 - (sqrtThreeHat : ℝ) ∧ Real.sqrt 3 - (sqrtThreeHat : ℝ) ≤ 1/10^20 := by
  have h := Real.sq_sqrt (x := 3) (by norm_num)
  have hn := Real.sqrt_nonneg 3
  have h₁ : ((sqrtThreeHat : ℝ)^2) ≤ 3 := by norm_num [sqrtThreeHat]
  have h₂ : (3 : ℝ) ≤ ((sqrtThreeHat : ℝ) + 1/10^20)^2 := by norm_num [sqrtThreeHat]
  have hpos : 0 ≤ (sqrtThreeHat : ℝ) := by norm_num [sqrtThreeHat]
  have hpos' : 0 ≤ (sqrtThreeHat : ℝ) + 1/10^20 := by positivity
  have hl : (sqrtThreeHat : ℝ) ≤ Real.sqrt 3 := by nlinarith
  have hu : Real.sqrt 3 ≤ (sqrtThreeHat : ℝ) + 1/10^20 := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem norm_incrementHat_error (i : ℕ) :
    ‖replayIncrement i - incrementHat i‖ ≤ ((replayLength : ℝ)/2) * (1/10^20) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hc : 0 ≤ ((replayLength : ℝ)/2) := by norm_num [replayLength]
  have hp := (abs_of_nonneg sqrtThree_error.1).trans_le sqrtThree_error.2
  have hz : (replayIncrement i - incrementHat i).re = 0 := by
    simp [replayIncrement_re, incrementHat, pairEmbedding, phaseHatQ, Rat.cast_div]
  have hi : (replayIncrement i - incrementHat i).im =
      if i < 128 then ((replayLength : ℝ)/2)*(Real.sqrt 3 - (sqrtThreeHat : ℝ))
      else -(((replayLength : ℝ)/2)*(Real.sqrt 3 - (sqrtThreeHat : ℝ))) := by
    by_cases h : i < 128 <;>
      simp [replayIncrement, incrementHat, pairEmbedding, phaseHatQ, Complex.mul_im, h] <;> ring
  rw [hz, abs_zero, zero_add, hi]
  split_ifs <;> simp only [abs_neg, abs_mul, abs_of_nonneg hc] <;>
    exact mul_le_mul_of_nonneg_left hp hc

private theorem mode_sq_bound (k : ℤ) (hk : k ∈ endpointModes) : (k : ℝ)^2 ≤ 625 := by
  have hb := Finset.mem_Icc.1 hk
  have hab : |(k : ℝ)| ≤ 25 := abs_le.2 ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq (by norm_num)

theorem norm_laplaceHat_le (k : ℤ) (hk : k ∈ endpointModes) :
    ‖(laplaceHat k : ℂ)‖ ≤ 40*625 := by
  have hπ : (2*(piHat : ℝ))^2 ≤ 40 := by norm_num [piHat]
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold laplaceHat laplaceHatQ
  push_cast
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hπ (mode_sq_bound k hk) (sq_nonneg _) (by norm_num)

theorem norm_laplaceHat_error (k : ℤ) (hk : k ∈ endpointModes) :
    ‖((heatSymbol k - laplaceHat k : ℝ) : ℂ)‖ ≤ (32 * 625 : ℝ)/10^20 := by
  have hf : heatSymbol k - laplaceHat k =
      -4 * (Real.pi - (piHat : ℝ)) * (Real.pi + (piHat : ℝ)) * (k : ℝ)^2 := by
    unfold heatSymbol laplaceHat laplaceHatQ
    push_cast
    ring
  have hπ : 0 ≤ Real.pi + (piHat : ℝ) := by
    have := Real.pi_pos
    norm_num [piHat]
    linarith
  have hπ' : Real.pi + (piHat : ℝ) ≤ 8 := by
    have := Real.pi_lt_four
    norm_num [piHat]
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, hf]
  simp only [abs_mul, abs_neg, abs_of_nonneg hπ, abs_of_nonneg (sq_nonneg (k : ℝ)),
    show |(4 : ℝ)| = 4 by norm_num]
  have h₁ : (4 : ℝ) * |Real.pi - (piHat : ℝ)| ≤ 4 * (1/10^20) :=
    mul_le_mul_of_nonneg_left abs_pi_error (by norm_num)
  have h₂ : (4 : ℝ) * |Real.pi - (piHat : ℝ)| * (Real.pi + (piHat : ℝ)) ≤ 4 * (1/10^20) * 8 :=
    mul_le_mul h₁ hπ' hπ (by norm_num)
  exact (mul_le_mul h₂ (mode_sq_bound k hk) (sq_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem norm_polyFun_weight_le (w : ℤ → ℂ) (A : ℝ)
    (hw : ∀ k ∈ endpointModes, ‖w k‖ ≤ A) (i : ℕ) (t : ℝ) :
    ‖polyFun w i t‖ ≤ A * ‖polyFun (fun _ => 1) i t‖ := by
  rw [state_norm_eq, state_norm_eq, ← tsum_mul_left]
  refine (summable_coeff_norm _).tsum_le_tsum (fun k => ?_)
    ((summable_coeff_norm _).mul_left A)
  rw [coeff_polyFun, coeff_polyFun, one_mul, norm_mul]
  by_cases hk : k ∈ endpointModes
  · exact mul_le_mul_of_nonneg_right (hw k hk) (norm_nonneg _)
  · simp [timePolynomial_outside_modes i k hk]

private theorem polyFun_weight_sub (a b : ℤ → ℂ) (i : ℕ) (t : ℝ) :
    polyFun (fun k => a k - b k) i t = polyFun a i t - polyFun b i t := by
  apply WeightedLp.ext_coeff
  funext k
  rw [WeightedLp.coeff_sub, Pi.sub_apply]
  simp only [coeff_polyFun, sub_mul]

private theorem heatBilinear_sub (a b : ℂ) (p : State) :
    heatBilinear (a - b) p p = heatBilinear a p p - heatBilinear b p p := by
  simp [heatBilinear, sub_smul]

private theorem center_bound_1610 (i : ℕ) (hi : i < 256) : ‖reconstructedCenter i‖ ≤ 1610 := by
  have h : ∀ j : Fin 256, (replayRow j.val).centerNorm ≤ 1610 := by native_decide
  exact (reconstructedCenter_bound i hi).trans (by exact_mod_cast h ⟨i, hi⟩)

/-- Replacing the two spectral constants in the finite polynomial residual costs
at most the uniform rational defect allowance. -/
theorem residualPath_perturb (i : ℕ) (hi : i < 256) :
    ‖reconstructedDefect i - residualPath laplaceHat (incrementHat i) i‖ ≤
      (defectAllowance : ℝ) := by
  apply (ContinuousMap.norm_le _ (by norm_num [defectAllowance])).2
  intro t
  let z := replayIncrement i
  let z' := incrementHat i
  let p := polyFun (fun _ => 1) i (t : ℝ)
  let Δ := polyFun (fun k => (heatSymbol k : ℂ) - (laplaceHat k : ℂ)) i (t : ℝ)
  let L := polyFun (fun k => laplaceHat k) i (t : ℝ)
  have hp : ‖p‖ ≤ 1610 := ((reconstructedCenter i).norm_coe_le_norm t).trans (center_bound_1610 i hi)
  have hD : ‖Δ‖ ≤ ((32 * 625 : ℝ)/10^20) * 1610 := by
    have h : ∀ k ∈ endpointModes,
        ‖(heatSymbol k : ℂ) - (laplaceHat k : ℂ)‖ ≤ (32 * 625 : ℝ)/10^20 := by
      intro k hk
      rw [← Complex.ofReal_sub]
      exact norm_laplaceHat_error k hk
    exact (norm_polyFun_weight_le _ _ h i t).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hL : ‖L‖ ≤ (40*625 : ℝ)*1610 :=
    (norm_polyFun_weight_le _ _ norm_laplaceHat_le i t).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hz : ‖z - z'‖ ≤ ((replayLength : ℝ)/2) * (1/10^20) := norm_incrementHat_error i
  change ‖(slope i t - z • polyFun (fun k => heatSymbol k) i t - heatBilinear z p p) -
    (slope i t - z' • L - heatBilinear z' p p)‖ ≤ _
  have hlin : Δ = polyFun (fun k => heatSymbol k) i t - L :=
    polyFun_weight_sub _ _ _ _
  have he :
      (slope i t - z • polyFun (fun k => heatSymbol k) i t - heatBilinear z p p) -
        (slope i t - z' • L - heatBilinear z' p p) =
        -(z • Δ + (z-z') • L + heatBilinear (z-z') p p) := by
    rw [hlin, heatBilinear_sub, smul_sub, sub_smul]
    abel
  have hq : ‖heatBilinear (z-z') p p‖ ≤ ((replayLength : ℝ)/2) * (1/10^20) * 1610 * 1610 :=
    (norm_heatBilinear_apply_le _ _ _).trans (by
      apply mul_le_mul (mul_le_mul hz hp (norm_nonneg _) (by norm_num [replayLength])) hp
        (norm_nonneg _) (by norm_num [replayLength]))
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hq).trans ?_
  simp only [norm_smul]
  rw [show ‖z‖ = (replayLength : ℝ) from norm_replayIncrement _]
  have hDs := mul_le_mul_of_nonneg_left hD (show 0 ≤ (replayLength : ℝ) by norm_num [replayLength])
  have hLs := mul_le_mul hz hL (norm_nonneg _) (by norm_num [replayLength])
  norm_num [replayLength, defectAllowance] at *
  linarith

end RadiiPolynomial.Examples.Fourier.ComplexHeat
