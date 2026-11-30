import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Numbers

/-! Head detection and the Cahn–Hilliard inverse-Laplacian tail. -/

noncomputable section

open RadiiPolynomial RadiiPolynomial.lpOneAlg

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation


/-- Norm bound on the inverse Laplacian in orders greater than the spatial
cutoff. The zeroth mode is separate. -/
private theorem tailSymbol_bound (K : ℕ) (n : Grid) :
    ‖if K < n.1.natAbs then lapRescale n.1 else (0 : ℂ)‖ ≤
      1 / (Real.pi * (K+1))^2 := by
  split_ifs with hk
  · have hn : n.1 ≠ 0 := by
      intro he
      simp [he] at hk
    have hk' : (K + 1 : ℝ) ≤ |(n.1 : ℝ)| := by
      have he : (K+1 : ℕ) ≤ n.1.natAbs := Nat.succ_le_of_lt hk
      have hz : ((K + 1 : ℕ) : ℤ) ≤ |n.1| := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast he
      exact_mod_cast hz
    have hp : 0 < Real.pi * (K+1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    have ha : 0 ≤ Real.pi * (K+1) := hp.le
    have hw : (Real.pi * (K+1))^2 ≤ (Real.pi * |(n.1 : ℝ)|)^2 :=
      pow_le_pow_left₀ ha hmul 2
    rw [lapRescale, ite_eq_right hn, norm_inv, lap, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_pow, abs_mul, abs_of_pos Real.pi_pos, one_div]
    exact inv_anti₀ (sq_pos_of_pos hp) hw
  · simp only [norm_zero]
    positivity

def inverseLaplacianTail (K : ℕ) : Family →L[ℂ] Family :=
  diagCLM (fun n : Grid => if K < n.1.natAbs then lapRescale n.1 else 0)
    (1 / (Real.pi * (K+1))^2) (tailSymbol_bound K)

theorem inverseLaplacianTail_norm (K : ℕ) :
    ‖inverseLaplacianTail K‖ ≤ 1 / (Real.pi * (K+1))^2 := by
  exact norm_diagCLM_le _ _ _ (by positivity)

/-- Direct multiplier estimate for the supported tail of the derivative
defect, including the cubic's full bilaterally weighted product. -/
theorem inverseLaplacianTail_cubic_norm (K : ℕ) (β u : Family) (v : Family) :
    ‖inverseLaplacianTail K ((β * (1 - 3 * u^2)) * v)‖ ≤
      (‖β‖ * (1 + 3 * ‖u‖^2) / (Real.pi * (K+1))^2) * ‖v‖ := by
  have hmul : ‖β * (1 - 3 * u^2)‖ ≤ ‖β‖ * (1 + 3 * ‖u‖^2) := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    gcongr
    calc
      ‖(3 : Family) * u^2‖ = 3 * ‖u^2‖ := by
        rw [show (3 : Family) * u^2 = (3 : ℂ) • u^2 by simp only [Algebra.smul_def, map_ofNat], norm_smul]
        norm_num
      _ ≤ 3 * ‖u‖^2 := by gcongr; exact norm_pow_le _ _
  calc
    ‖inverseLaplacianTail K ((β * (1 - 3 * u^2)) * v)‖ ≤
      (1 / (Real.pi * (K+1))^2) * ‖(β * (1 - 3 * u^2)) * v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (inverseLaplacianTail_norm K) (norm_nonneg _))
    _ ≤ (1 / (Real.pi * (K+1))^2) * ((‖β‖ * (1 + 3 * ‖u‖^2)) * ‖v‖) := by
      exact mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))) (by positivity)
    _ = _ := by ring

/-- The discarded spatial indices, with no condition on either parameter index. -/
def SpatialBand (K : ℕ) (a : Family) : Prop :=
  ∀ n : Grid, K < n.1.natAbs → toRealSeq a n = 0

theorem center_band : SpatialBand 20 approximation := by
  intro n hn
  rw [approximation_coeff]
  apply ite_eq_right
  intro h
  simp only [modeBox, Finset.mem_product, Finset.mem_Icc] at h
  have hh : (n.1.natAbs : ℤ) ≤ 20 := by rw [Int.natCast_natAbs]; exact abs_le.mpr h.1
  omega

theorem SpatialBand.mul {i j : ℕ} {a b : Family}
    (ha : SpatialBand i a) (hb : SpatialBand j b) : SpatialBand (i+j) (a*b) := by
  intro n hn
  rw [toRealSeq_mul_tsum]
  have hz : ∀ m : Grid, toRealSeq a (n-m) * toRealSeq b m = 0 := by
    intro m
    by_cases hm : j < m.1.natAbs
    · rw [hb m hm, mul_zero]
    · have h : n.1.natAbs ≤ (n-m).1.natAbs + m.1.natAbs := by
        have he := Int.natAbs_add_le (n.1-m.1) m.1
        simpa only [sub_add_cancel, Prod.fst_sub] using he
      rw [ha (n-m) (by omega), zero_mul]
  simp_rw [hz, tsum_zero]

theorem SpatialBand.add {K : ℕ} {a b : Family}
    (ha : SpatialBand K a) (hb : SpatialBand K b) : SpatialBand K (a+b) := by
  intro n hn
  rw [toRealSeq_add, Pi.add_apply, ha n hn, hb n hn, add_zero]

theorem SpatialBand.sub {K : ℕ} {a b : Family}
    (ha : SpatialBand K a) (hb : SpatialBand K b) : SpatialBand K (a-b) := by
  intro n hn
  rw [toRealSeq_sub, Pi.sub_apply, ha n hn, hb n hn, sub_zero]

theorem SpatialBand.smul {K : ℕ} {a : Family} (ha : SpatialBand K a) (z : ℂ) :
    SpatialBand K (z • a) := by
  intro n hn
  rw [toRealSeq_smul, Pi.smul_apply, ha n hn, smul_zero]

private theorem atom_band_zero (p q : ℤ) : SpatialBand 0 (familyAtom (0,p,q)) := by
  intro n hn
  rw [toRealSeq_single, ite_eq_right]
  intro he
  simp [he] at hn

private theorem one_band (K : ℕ) : SpatialBand K (1 : Family) := by
  intro n hn
  rw [one_eq_single_zero, toRealSeq_single, ite_eq_right]
  intro h
  simp [h] at hn

theorem beta_band : SpatialBand 0 chartBeta := by
  have h₁ : SpatialBand 0 gen₁ := ((atom_band_zero 1 0).add (atom_band_zero (-1) 0)).smul _
  have h₂ : SpatialBand 0 gen₂ := ((atom_band_zero 0 1).add (atom_band_zero 0 (-1))).smul _
  have h₂s : SpatialBand 0 (gen₂^2) := by
    rw [pow_two]
    exact h₂.mul h₂
  have h41 : SpatialBand 0 (41 : Family) := by
    rw [show (41 : Family) = (41 : ℂ) • (1 : Family) by
      simp only [Algebra.smul_def, map_ofNat, mul_one]]
    exact (one_band 0).smul _
  exact h41.sub ((((one_band 0).add h₁).mul ((one_band 0).sub h₂s)).smul _)

theorem multiplier_band :
    SpatialBand 40 (chartBeta * (1 - 3 * approximation^2)) := by
  have h₂ : SpatialBand 40 (approximation^2) := by
    rw [pow_two]
    exact center_band.mul center_band
  rw [show (3 : Family) * approximation^2 = (3 : ℂ) • approximation^2 by
    simp only [Algebra.smul_def, map_ofNat]]
  exact beta_band.mul ((one_band 40).sub (h₂.smul _))

/-- The full polynomial multiplier cannot return a high input column into
the finite spatial head. Negative input modes obey the same bound. -/
theorem multiplier_aboveHead (m n : Grid) (hm : 60 < m.1.natAbs) (hn : n.1.natAbs ≤ 20) :
    toRealSeq ((chartBeta * (1 - 3 * approximation^2)) * familyAtom m) n = 0 := by
  rw [toRealSeq_mul_single, mul_one]
  apply multiplier_band
  have h : m.1.natAbs ≤ n.1.natAbs + (n-m).1.natAbs := by
    have he := Int.natAbs_add_le n.1 (-(n.1-m.1))
    have hc : n.1 + -(n.1-m.1) = m.1 := by omega
    rw [hc, Int.natAbs_neg] at he
    exact he
  omega

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
