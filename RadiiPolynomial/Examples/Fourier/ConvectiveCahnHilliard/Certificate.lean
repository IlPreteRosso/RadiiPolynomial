import RadiiPolynomial.Applications.Fourier.PolynomialRateSystem
import RadiiPolynomial.Examples.Fourier.ConvectiveCahnHilliard.Columns

/-! The quadratic convection and cubic diffusion terms act on one Fourier unknown.
Their compensated multipliers have respective norm bounds `|D|` and `2`. -/

open scoped ENNReal NNReal Matrix DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier

noncomputable section
namespace RadiiPolynomial.Examples.ConvectiveCahnHilliard
local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The rates are the square and cube of the Fourier unknown. -/
def directRates : Fin 2 → CompPoly 1 :=
  ![.mul (.X 0) (.X 0), .mul (.mul (.X 0) (.X 0)) (.X 0)]

/-- The coefficient residual subtracts the forcing. Choosing `−ε cos` gives the term `+ε cos` in the equation. -/
def directForcing (ε : ℝ) : V := fun _ => -cosineForcing ε

theorem directForcing_bound (ε : ℝ) : ‖directForcing ε‖ ≤ |ε| := by
  change ‖fun _ : Fin 1 => -(cosineForcing ε : X)‖ ≤ |ε|
  rw [pi_norm_const, norm_neg]
  exact norm_cosineForcing_le_unit (p := 1) ε

private theorem scalarRate_zero (t : Fin 2) :
    PolynomialRateSystem.scalarRate hrow (directRates t) (0 : V) = 0 := by
  fin_cases t <;> simp [PolynomialRateSystem.scalarRate, directRates, CompPoly.evalBanach]

private theorem DscalarRate_zero (t : Fin 2) :
    PolynomialRateSystem.DscalarRate hrow (directRates t) (0 : V) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [PolynomialRateSystem.DscalarRate_apply]
  fin_cases t <;> simp [directRates, CompPoly.pderiv, CompPoly.evalBanach]

private theorem headProj_zero : (Pi.headProj F : V →L[ℂ] V) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply ext_coeff
  funext n
  simp [Pi.headProj_apply, coeff_headProj]

private theorem tailProj_id : (Pi.tailProj F : V →L[ℂ] V) = ContinuousLinearMap.id ℂ V := by
  rw [Pi.tailProj_eq_id_sub_headProj, headProj_zero, sub_zero]

private theorem linPart_id : PolynomialSystem.linPart F μ Mh = ContinuousLinearMap.id ℂ V := by
  simp [PolynomialSystem.linPart, Mh, tailProj_id]

private theorem blockMap_id : Pi.blockMap F μ (0 : V →L[ℂ] V) Mh = ContinuousLinearMap.id ℂ V := by
  simp [Pi.blockMap, Mh, tailProj_id]

private theorem G_zero (D ε : ℝ) :
    PolynomialRateSystem.G hrow F μ hd Mh (e D) (he D) directRates (directForcing ε) (0 : V) =
      -PolynomialSystem.AX F μ hd Mh (directForcing ε) := by
  simp [PolynomialRateSystem.G, PolynomialRateSystem.mapRates, scalarRate_zero]

private theorem DG_zero (D : ℝ) :
    PolynomialRateSystem.DG hrow F μ Mh (e D) (he D) directRates (0 : V) =
      ContinuousLinearMap.id ℝ V := by
  simp [PolynomialRateSystem.DG, PolynomialRateSystem.DmapRates, DscalarRate_zero, linPart_id]
  rfl

private theorem Y_bound (D ε : ℝ) (hε : |ε| ≤ 1 / 32) :
    ‖PolynomialRateSystem.G hrow F μ hd Mh (e D) (he D) directRates (directForcing ε) (0 : V)‖ ≤
      (1 / 16 : ℝ) := by
  rw [G_zero, norm_neg]
  calc
    _ ≤ ‖PolynomialSystem.AX F μ hd Mh‖ * ‖directForcing ε‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * |ε| := mul_le_mul norm_AX_le (directForcing_bound ε) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

/-- The direct rate majorants at the physical radius 1 / 8 are 1 / 4 and 3 / 64. -/
theorem direct_majorants (t : Fin 2) :
    (directRates t).lipschitzBoundK 1 1 (fun _ => (1 / 8 : ℝ)) -
      (directRates t).lipschitzBoundK 1 1 (fun _ => 0) =
        (![1 / 4, 3 / 64] : Fin 2 → ℝ) t := by
  fin_cases t <;> norm_num [directRates, CompPoly.lipschitzBoundK, CompPoly.normBoundK]

/-- The uniform corner has a strict negative margin. -/
theorem direct_radii_value : generalRadiiPolynomial (1 / 16) 0 0 (fun _ => 11 / 4) (1 / 8) =
    -(5 / 256 : ℝ) := by norm_num [generalRadiiPolynomial]

/-- Coefficient residual of the one-unknown system, evaluated at each Fourier mode. -/
abbrev directRaw (D ε : ℝ) (v : V) := PolynomialRateSystem.rawF μ (e D) directRates (directForcing ε) v

/-- Literal coefficient readout, including the regularized zero-mode symbol. -/
theorem direct_raw_literal (D ε : ℝ) (v : V) (n : ℤ) :
    directRaw D ε v 0 n =
      (if n = 0 then (1 : ℂ) else (n : ℂ)^2-(n : ℂ)^4 / 2) * coeff (v 0) n -
      (Complex.I * (D : ℂ) * n / 2) * square (v 0) n - (n : ℂ)^2 * cube (v 0) n +
      (ε : ℂ) * cosCoeff n := by
  simp [directRaw, PolynomialRateSystem.rawF, μ, e, directRates, directForcing,
    square, cube, PolynomialFace.rawEval, Fin.sum_univ_two]
  ring

/-- The raw zero mode is exactly the prescribed mean constraint. -/
theorem direct_raw_iff (D ε : ℝ) (v : V) : directRaw D ε v = 0 ↔ CoeffEq D ε (v 0) := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun (congrFun h 0) (0 : ℤ)
      rw [direct_raw_literal] at h0
      simpa [cosCoeff] using h0
    · intro n hn
      have hz := congrFun (congrFun h 0) n
      rw [direct_raw_literal] at hz
      simpa [hn] using hz
  · rintro ⟨hm, heq⟩
    funext i n
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rw [direct_raw_literal]
    by_cases hn : n = 0
    · subst n; simp [hm, cosCoeff]
    · simpa [hn] using heq n hn

private theorem direct_vector_zero (D ε : ℝ) (hD : |D| ≤ 1) (hε : |ε| ≤ 1 / 32) :
    ∃! v ∈ closedBall (0 : V) (1 / 8), directRaw D ε v = 0 := by
  apply PolynomialRateSystem.existsUnique_rawF hrow F μ hd Mh (e D) (he D) directRates (directForcing ε)
    (0 : V →L[ℂ] V) (fun n _ => det_unit n)
    (xBar := 0) (Y₀ := 1 / 16) (Z₀ := 0) (Z₁ := 0) (Z₂ := 11 / 4)
    (N := ![1 / 4, 3 / 64]) (β := 0) (δ := fun _ => 1 / 8) (by norm_num)
  -- Y₀. Only the cosine forcing remains at the centre.
  · exact Y_bound D ε hε
  -- Z₀. The head is empty.
  · simp [headProj_zero, Mh]
  -- Z₁. The derivative and its approximation are the identity at zero.
  · rw [DG_zero, blockMap_id]
    change ‖(ContinuousLinearMap.id ℝ V) - ContinuousLinearMap.id ℝ V‖ ≤ 0
    simp
  -- hN. At radius `r`, the two rate variations are bounded by `2r` and `3r²`.
  · intro t
    simp only [weight_one, zero_add]
    change (directRates t).lipschitzBoundK 1 1 (fun _ => 1 / 8) -
      (directRates t).lipschitzBoundK 1 1 (fun _ => 0) ≤ (![1 / 4, 3 / 64] : Fin 2 → ℝ) t
    exact (direct_majorants t).le
  -- hb. The centre is zero.
  · intro i; simp
  -- hδ. Each component uses the full radius.
  · intro i; exact le_rfl
  -- hZ₂. The column caps give `2 |D| + 6r ≤ 11/4` at `r = 1/8`.
  · intro i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rw [Fin.sum_univ_two]
    have h0 := projected_column_le D (0 : Fin 2)
    have h1 := projected_column_le D (1 : Fin 2)
    norm_num [columnBound] at h0 h1 ⊢
    linarith
  -- hrad. The radii polynomial is strictly negative.
  · rw [direct_radii_value]
    norm_num

/-- Read the single component of the product-space certificate in the scalar coefficient space. -/
private theorem direct_coefficient_zero (D ε : ℝ) (hD : |D| ≤ 1) (hε : |ε| ≤ 1 / 32) :
    ∃! a : X, ‖a‖ ≤ 1 / 8 ∧ CoeffEq D ε a := by
  obtain ⟨v, ⟨hv, hz⟩, hu⟩ := direct_vector_zero D ε hD hε
  have hnorm : ‖v‖ ≤ (1 / 8 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  refine ⟨v 0, ⟨(norm_le_pi_norm v 0).trans hnorm, (direct_raw_iff D ε v).1 hz⟩, ?_⟩
  rintro a ⟨ha, heq⟩
  let w : V := fun _ => a
  have hw : w ∈ closedBall (0 : V) (1 / 8) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, w, pi_norm_const] using ha
  have hwz : directRaw D ε w = 0 := (direct_raw_iff D ε w).2 heq
  exact congrFun (hu w ⟨hw, hwz⟩) 0

/-- The unique zero-mean solution of the original coefficient equations in the radius-1/8 ball. -/
theorem direct_coefficient (D ε : ℝ) (hD : |D| ≤ 1) (hε : |ε| ≤ 1 / 32) :
    CoefficientCertificate D ε := by
  simpa only [CoefficientCertificate, Metric.mem_closedBall, dist_zero_right] using
    direct_coefficient_zero D ε hD hε

end RadiiPolynomial.Examples.ConvectiveCahnHilliard
end
