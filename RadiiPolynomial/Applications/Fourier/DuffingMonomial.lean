import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Bilateral.GeometricRatio
import RadiiPolynomial.Applications.Fourier.Duffing
import RadiiPolynomial.Applications.Fourier.Monomial

/-!
# The Duffing family of degree `d` on `ℓ²`

The equation `u'' + c₁ u' + c₂ u − u^d = c₃ cos t` with the `2π`-periodic ansatz
`u = ∑ aₙ e^{int}` becomes the raw Fourier map
`F_n(a) = (−n² + i c₁ n + c₂) aₙ − (a^{⋆d})ₙ − c₃ bₙ`, `b_{±1} = 1/2`.
This module instantiates the Fourier family of degree `d`, `RadiiPolynomial.Fourier.Monomial`
(`Applications/Fourier/Monomial.lean`), at the Duffing symbol `duffing c₁ c₂` and the forcing
`forcing c₃` of `Applications/Fourier/Duffing.lean`, for every real `(c₁, c₂, c₃)`, head
`headF N` and degree `d = e + 1`.

* `rawF_duffing`: the family's raw map at the Duffing data is the book's `F_n`.
* `duffing_existsUnique`: on the carrier `X = ℓ²_m(ℤ; ℂ)` of a positive weight `m` with
  `hm : Moderate m m 1`, the finiteness of the fibre sums `S_{e+1}(n)`, a certificate
  `Cert (headF N) (duffing c₁ c₂) hm e`, a tail bound `‖τₙ‖ √S_{e+1}(n) ≤ T` and the radii
  inequality give a unique zero of the raw Fourier map in the closed ball of radius `r₀` around
  the candidate. The statement asserts a zero only through these hypotheses.
* `norm_tailSymbol_duffing_mul_sqrt_le_geom_three`: on the geometric weight `ν ^ |k|`, `1 < ν`,
  under `−(N+1)(N+2) ≤ c₂ < (N+1)²`, the tail bound at degree three holds with
  `T = √(S₃(N+1)) / (κ (N + 1))`, `κ = N + 1 − c₂/(N + 1)`, `S₃ = geomFibreSum₃ ν`
  (the linear lower bound `duffing_lower_linear` and the tail producer of
  `Bilateral/GeometricRatio.lean`); a certificate of degree three on that weight then supplies
  numbers only.
-/

open RadiiPolynomial.Fourier (cosineForcing coeff_cosineForcing)

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.Fourier.DuffingMonomial

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.Monomial RadiiPolynomial.Fourier.IkData
open RadiiPolynomial.Fourier.Duffing
  (duffing duffing_ne_zero norm_tailSymbol_duffing_le duffing_lower_linear)

/-! ### A. The raw map at the Duffing data -/

section RawMap

variable {m : ℤ → ℝ} [PosWeight m] {c₁ c₂ c₃ : ℝ}

/-- **The raw Fourier map at the Duffing data of degree `d`**:
`F_n(a) = (−n² + i c₁ n + c₂) aₙ − (a^{⋆d})ₙ − c₃ bₙ`. -/
theorem rawF_duffing (d : ℕ) (a : WeightedLp ℤ (WeightedScalar ℂ m) 2) (n : ℤ) :
    rawF d (duffing c₁ c₂) (cosineForcing c₃) a n =
      (-(n : ℂ) ^ 2 + Complex.I * c₁ * n + c₂) * coeff a n -
        multiConvCoeff (fun _ : Fin d => a) n - c₃ * (if n = 1 ∨ n = -1 then 1 / 2 else 0) := by
  rw [rawF, duffing, coeff_cosineForcing, Fourier.cosCoeff]

end RawMap

/-! ### B. The existence theorem -/

section Existence

variable {m : ℤ → ℝ} [PosWeight m] {c₁ c₂ c₃ : ℝ} {N : ℕ}

/-- **The Duffing existence theorem of degree `e + 1`: a unique zero of the Fourier map in the
ball**, for a weight `m` with `hm : Moderate m m 1` and finite fibre sums `S_{e+1}`: under
`(N+1)² > c₂`, a certificate, `supp (c₃ b) ⊆ headF N`, the tail bound `T`, the bounds `Y₀`,
`Z₁`, `K ≥ √(U² + T²)`, `ρ ≥ ‖ā‖` and the radii inequality with curvature
`(e + 1) K H_e(ρ + r, ρ)`, the raw Fourier map
`F_n(a) = (−n² + i c₁ n + c₂) aₙ − (a^{⋆(e+1)})ₙ − c₃ bₙ` has a unique zero in the closed ball
of radius `r₀` around the candidate. -/
theorem duffing_existsUnique (hm : Moderate m m 1) (hN : c₂ < ((N : ℝ) + 1) ^ 2) {e : ℕ}
    (hS : ∀ n, Summable (fibreRatioSq m (e + 1) n))
    (cert : Cert (headF N) (duffing c₁ c₂) hm e)
    (hg : ∀ k ∉ headF N, coeff (cosineForcing (w := m) (p := 2) c₃) k = 0) {T : ℝ}
    (hT : ∀ n, ‖tailSymbol ((headF N : Finset ℤ) : Set ℤ) (duffing c₁ c₂) n‖ *
      √(∑' k, fibreRatioSq m (e + 1) n k) ≤ T) {Y₀ Z₁ K ρ r₀ : ℝ}
    (hY₀ : ‖G hS (headF N) (duffing c₁ c₂) hT cert.M (cosineForcing c₃) cert.abar‖ ≤ Y₀)
    (hZ₁ : cert.H ^ 2 + (‖centreSymbol (headF N) cert.abar cert.abar_supp e‖ /
      ‖duffing c₁ c₂ ((N : ℤ) + 1)‖) ^ 2 ≤ Z₁ ^ 2) (hZ₁0 : 0 ≤ Z₁)
    (hK : cert.U ^ 2 + T ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) (hρ : ‖cert.abar‖ ≤ ρ) (hr₀ : 0 < r₀)
    (hrad : generalRadiiPolynomial Y₀ cert.Z₀ Z₁
      (fun r => ((e + 1 : ℕ) : ℝ) * K * powDivDiff (ρ + r) ρ e) r₀ < 0) :
    ∃! a ∈ Metric.closedBall cert.abar r₀,
      ∀ n : ℤ, rawF (e + 1) (duffing c₁ c₂) (cosineForcing c₃) a n = 0 := by
  have hZ1' : ‖DG hS (headF N) (duffing c₁ c₂) hT cert.M cert.abar -
      blockMap (headF N) (duffing c₁ c₂)
        (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm)
          (centreSymbol (headF N) cert.abar cert.abar_supp e)) cert.M‖ ≤ Z₁ := by
    refine (norm_DG_sub_B0_le hm hS (headF N) (duffing c₁ c₂) hT cert.M cert.abar_supp cert.hPM
      cert.hH (norm_tailSymbol_duffing_le hN)).trans ?_
    rw [mul_one, inv_mul_eq_div]
    exact (Real.sqrt_le_sqrt hZ₁).trans_eq (Real.sqrt_sq hZ₁0)
  have hK' := (norm_id_compContinuousMultilinearMap_le_of_bounds hS (headF N) (duffing c₁ c₂) hT
    cert.M cert.hPM cert.hU).trans ((Real.sqrt_le_sqrt hK).trans_eq (Real.sqrt_sq hK0))
  obtain ⟨a, ⟨ha, hFa⟩, hu⟩ := existsUnique_rawF hm hS (headF N) (duffing c₁ c₂) hT cert.M
    (cosineForcing c₃) cert.abar_supp cert.hPM hg (duffing_ne_zero hN)
    hr₀ hY₀ cert.hZ₀ hZ1' hK' hρ hrad
  exact ⟨a, ⟨ha, fun n => congrFun hFa n⟩, fun z ⟨hz, hz0⟩ => hu z ⟨hz, funext hz0⟩⟩

end Existence

/-! ### C. The tail bound at degree three on the geometric weight -/

section GeometricTail

variable {ν : PosReal} {c₁ c₂ : ℝ} {N : ℕ}

/-- **The tail bound of degree three on the geometric weight** `ν ^ |k|` (`1 < ν`): under
`−(N+1)(N+2) ≤ c₂ < (N+1)²`, the Duffing tail multiplier satisfies, for every `n`,
`‖τₙ‖ √S₃(n) ≤ √(S₃(N+1)) / (κ (N + 1))` with `κ = N + 1 − c₂/(N + 1)` and
`S₃ = geomFibreSum₃ ν` (on the head `τ` vanishes; off it `κ |n| ≤ |μₙ|` and
`norm_mul_sqrt_tsum_fibreRatioSq_geom_three_le`). -/
theorem norm_tailSymbol_duffing_mul_sqrt_le_geom_three (hν : 1 < (ν : ℝ))
    (hN : c₂ < ((N : ℝ) + 1) ^ 2) (hc₂ : -(((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ c₂) (n : ℤ) :
    ‖tailSymbol ((headF N : Finset ℤ) : Set ℤ) (duffing c₁ c₂) n‖ *
        √(∑' k, fibreRatioSq (fun k : ℤ => (ν : ℝ) ^ k.natAbs) 3 n k) ≤
      √(geomFibreSum₃ ν (N + 1)) / (((N : ℝ) + 1 - c₂ / ((N : ℝ) + 1)) * (N + 1)) := by
  have ha : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hκ : 0 < (N : ℝ) + 1 - c₂ / ((N : ℝ) + 1) := by
    rw [sub_pos, div_lt_iff₀ ha]
    nlinarith
  rw [tailSymbol_headF]
  by_cases hn : N < n.natAbs
  · refine norm_mul_sqrt_tsum_fibreRatioSq_geom_three_le hν _ hκ N (fun k hk => ?_) n hn
    have hkZ : k ∉ headZ N := by
      simp only [headZ, Set.mem_ofPred_eq, not_le, Int.abs_eq_natAbs]
      exact_mod_cast hk
    have hl := duffing_lower_linear (c₁ := c₁) hc₂ k hkZ
    rw [norm_ik, Int.abs_eq_natAbs, Int.cast_natCast] at hl
    have hk0 : (0 : ℝ) < k.natAbs := by exact_mod_cast (show 0 < k.natAbs by omega)
    rw [tailSymbol_of_notMem hkZ, norm_inv, one_div]
    exact inv_anti₀ (mul_pos hκ hk0) hl
  · have hnZ : n ∈ headZ N := by
      simp only [headZ, Set.mem_ofPred_eq, Int.abs_eq_natAbs]
      exact_mod_cast not_lt.1 hn
    rw [tailSymbol_of_mem hnZ, norm_zero, zero_mul]
    exact div_nonneg (Real.sqrt_nonneg _) (mul_pos hκ ha).le

end GeometricTail

end RadiiPolynomial.Fourier.DuffingMonomial

end
