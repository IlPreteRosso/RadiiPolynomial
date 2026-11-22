import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Compatibility.ProductConvolution
import RadiiPolynomial.Applications.Fourier.PolynomialFace
import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Certificate

/-!
# Book §10.1 Helmholtz–Duffing on the polynomial carrier: the endpoint through the polynomial face

The Duffing problem of `Polynomial/Certificate.lean` on the physical carrier `X = ℓ²_m(ℤ; ℂ)`,
`m_n = (1 + |n|)²`, read as a semilinear polynomial problem on the convolution algebra
`A = ConvolutionAlgebra (WeightedScalar ℂ polyWeight) 2 polyRowBound` of the row bound `K = 10`,
whose unit has norm `‖1‖ = K m₀ = 10`. The nonlinearity is the syntax `X 0 * X 0` of one unknown.

* The family map `PolynomialFace.G` at the stored head matrix, symbol and forcing is the stored
  preconditioned map `Fourier.Quadratic.G` (`G_eq`): the `ℓ^∞` product is the row-bounded product
  followed by the inclusion `ι` (`Bilateral.incl_convCLM_eq_prodCLM`), and `A_X = A_Y ∘ ι`
  (`AX_eq`).
* The stored data supply `Y₀`, `Z₀`, `Z₁` (at the centre the two derivatives agree, `DG_eq`) and
  `‖A_X‖ ≤ 18` (`norm_AX_le`).
* The `Z₂` premise is the derivative variation of the family at `f = X 0 * X 0`, stated in the
  physical norm (product constant `K`, unit norm `m₀ = 1`): the centred difference of the
  directional recursion `lipschitzBoundK K m₀` at the physical radii `β + δ` and `β` is `2 K δ`
  (`lipschitzBoundK_sq_sub`, the same value at every unit value), so
  `Z₂ r = ‖A_X‖ · 2 K r ≤ 360 r`, and the radii inequality holds at `Z₂ = 360` and the radius
  `1/10000` (`radii_360`). The square written `X 0 ^ 2` has the same constant.

The endpoint `existsUnique_raw_polyFace`: the raw Fourier map `rawF` has exactly one zero in the
closed ball of radius `1/10000` around `ā`, from `PolynomialFace.existsUnique_rawF`. Its statement
is that of the stored theorem `Polynomial.Certificate.existsUnique_raw`; the content of this file
is the route: the `Z₂` bound comes from the directional recursion of the polynomial in the
convolution algebra, not from a bound of the stored quadratic map.
-/

open RadiiPolynomial.Fourier (cosineForcing)

open scoped ENNReal DiscreteConvolution
open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
open RadiiPolynomial.Fourier.Duffing
  (forcing_supp duffing_ne_zero norm_tailSymbol_duffing_le summable_sq_tailSymbol_duffing_headF)
open FourierDuffing.Certificate (control_hN T2_le)
open FourierDuffing.Polynomial FourierDuffing.Polynomial.Certificate
open MvPolyBridge

noncomputable section

namespace FourierDuffing.Polynomial.Face

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- The tail symbol is square-summable. -/
theorem tail_summable : Summable fun k => ‖tailSymbol ((S : Finset ℤ) : Set ℤ) μ k‖ ^ 2 :=
  summable_sq_tailSymbol_duffing_headF control_hN

/-- The tail symbol is bounded. -/
theorem tail_bdd : BddAbove (Set.range fun k => ‖tailSymbol ((S : Finset ℤ) : Set ℤ) μ k‖) :=
  bddAbove_of_summable_sq tail_summable

/-- The nonlinearity: the square `X 0 * X 0` of one unknown. -/
abbrev sqPoly : CompPoly 1 := CompPoly.X 0 * CompPoly.X 0

/-- The symbol action `L_β`, `β = 2ā`, of the head block of the certificate. -/
abbrev centreAction : X →L[ℂ] X :=
  symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr polyModerate_raw)
    (betaOf S cert.abar cert.abar_supp)

/-- The outer operator of the family is `A_Y ∘ ι`. -/
theorem AX_eq :
    Fourier.PolynomialFace.AX S μ tail_bdd cert.M =
      AY S cert.M (S : Set ℤ) μ tail_summable ∘L incl := by
  rw [Fourier.PolynomialFace.AX, AY, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    headReal_comp_incl, tailInf_comp_incl]

/-- **The family map at the stored data is the stored preconditioned map.** -/
theorem G_eq (a : X) :
    Fourier.PolynomialFace.G polyRowBound S μ tail_bdd cert.M sqPoly g a =
      Fourier.Quadratic.G polyModerate_raw S μ tail_summable cert.M (cosineForcing 1) a := by
  rw [Fourier.PolynomialFace.G_apply, Fourier.Quadratic.G, ← g_eq_forcing,
    ← incl_convCLM_eq_prodCLM polyRowBound polyModerate_raw,
    ← ContinuousLinearMap.comp_apply (headReal S) incl, headReal_comp_incl,
    ← ContinuousLinearMap.comp_apply (tailInf _ μ tail_summable) incl, tailInf_comp_incl]
  rfl

/-- At the centre the family derivative is the stored derivative: both are derivatives of the
same map (`G_eq`). -/
theorem DG_eq :
    Fourier.PolynomialFace.DG polyRowBound S μ tail_bdd cert.M sqPoly cert.abar =
      (Fourier.Quadratic.DG polyModerate_raw S μ tail_summable cert.M
        cert.abar).restrictScalars ℝ := by
  have h1 :=
    Fourier.PolynomialFace.hasFDerivAt_G polyRowBound S μ tail_bdd cert.M sqPoly g cert.abar
  rw [show Fourier.PolynomialFace.G polyRowBound S μ tail_bdd cert.M sqPoly g =
    Fourier.Quadratic.G polyModerate_raw S μ tail_summable cert.M (cosineForcing 1) from
      funext G_eq] at h1
  have h2 : HasFDerivAt (Fourier.Quadratic.G polyModerate_raw S μ tail_summable cert.M
      (cosineForcing 1))
      ((Fourier.Quadratic.DG polyModerate_raw S μ tail_summable cert.M cert.abar).restrictScalars ℝ)
      cert.abar := by
    rw [Fourier.Quadratic.DG_eq, show Fourier.Quadratic.G polyModerate_raw S μ tail_summable cert.M
      (cosineForcing 1) = _ from
        funext (Fourier.Quadratic.G_eq polyModerate_raw S μ tail_summable cert.M
        (cosineForcing 1))]
    exact (hasFDerivAt_quadMap _ _ _ _).restrictScalars ℝ
  exact h1.unique h2

/-- **The `Z₁` bound** of the family derivative at the centre, from the stored head and tail
numbers (`Z1_ok`). -/
theorem Z1_family :
    ‖Fourier.PolynomialFace.DG polyRowBound S μ tail_bdd cert.M sqPoly cert.abar -
      (blockMap S μ centreAction cert.M).restrictScalars ℝ‖ ≤ ((Numbers.Z1Q : ℚ) : ℝ) := by
  have e : Fourier.PolynomialFace.DG polyRowBound S μ tail_bdd cert.M sqPoly cert.abar -
      (blockMap S μ centreAction cert.M).restrictScalars ℝ =
      (Fourier.Quadratic.DG polyModerate_raw S μ tail_summable cert.M cert.abar -
        blockMap S μ centreAction cert.M).restrictScalars ℝ := by
    rw [DG_eq]
    rfl
  rw [e, ContinuousLinearMap.norm_restrictScalars]
  refine (Fourier.Quadratic.norm_DG_sub_B0_le polyModerate_raw S μ tail_summable cert.M
    cert.abar_supp cert.hPM cert.hH (norm_tailSymbol_duffing_le control_hN)).trans ?_
  rw [mul_one, inv_mul_eq_div]
  exact (Real.sqrt_le_sqrt Z1_ok).trans_eq (Real.sqrt_sq bounds.2.2.2.1)

/-- **The stored bound `‖A_X‖ ≤ 18`**: `‖A_Y ∘ ι‖ ≤ √(U² + T2)` with `4 (U² + T2) ≤ 36²`. -/
theorem norm_AX_le : ‖Fourier.PolynomialFace.AX S μ tail_bdd cert.M‖ ≤ 18 := by
  rw [AX_eq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hι : ‖(incl : X →L[ℂ] WeightedLp ℤ (WeightedScalar ℂ polyWeight) ⊤)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine (mul_le_mul (norm_AY_le_sqrt_tsum S cert.M μ tail_summable cert.hPM) hι (norm_nonneg _)
    (Real.sqrt_nonneg _)).trans ?_
  rw [mul_one]
  have hU := pow_le_pow_left₀ (norm_nonneg _) cert.hU 2
  have hZ := bounds.2.2.1
  have h36 : ((Numbers.Z2Q : ℚ) : ℝ) = 36 := by norm_num [Numbers.Z2Q]
  rw [h36] at hZ
  refine (Real.sqrt_le_sqrt (?_ : _ ≤ (18 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  linarith [T2_le]

/-- **The centred difference of the physical directional recursion of `X 0 * X 0`** at the
physical radii `β + δ` and `β`, product constant `K = 10`: `2 K δ`, the same value at every unit
value `u`. -/
theorem lipschitzBoundK_sq_sub (u β δ : ℝ) :
    sqPoly.lipschitzBoundK 10 u (fun _ => β + δ) - sqPoly.lipschitzBoundK 10 u (fun _ => β) =
      2 * (10 * δ) := by
  change (CompPoly.mul (.X 0) (.X 0) : CompPoly 1).lipschitzBoundK 10 u _ -
    (CompPoly.mul (.X 0) (.X 0) : CompPoly 1).lipschitzBoundK 10 u _ = _
  simp only [CompPoly.lipschitzBoundK, CompPoly.normBoundK]
  ring

/-- The square written as a power has the same physical constant: `X 0 ^ 2` is `X 0 * X 0`. -/
example (u β δ : ℝ) :
    (CompPoly.X 0 ^ 2 : CompPoly 1).lipschitzBoundK 10 u (fun _ => β + δ) -
      (CompPoly.X 0 ^ 2 : CompPoly 1).lipschitzBoundK 10 u (fun _ => β) = 2 * (10 * δ) :=
  lipschitzBoundK_sq_sub u β δ

/-- **The radii inequality at `Z₂ = 360`** and the radius `1/10000`. -/
theorem radii_360 : generalRadiiPolynomial ((Numbers.Y0Q : ℚ) : ℝ) cert.Z₀ ((Numbers.Z1Q : ℚ) : ℝ)
    (fun _ => ((360 : ℚ) : ℝ)) (Numbers.radiusQ : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ (by decide +kernel)

/-- **The polynomial-carrier zero through the polynomial face**: the raw Fourier map has exactly
one zero in the closed ball of radius `1/10000` around `ā`. The statement is that of the stored
theorem `Polynomial.Certificate.existsUnique_raw`; the proof is the route through the family: the
`Z₂` premise is the physical directional recursion of `X 0 * X 0` (product constant `K = 10`), that
is the derivative variation of the polynomial in the convolution algebra (`‖1‖ = 10`). -/
theorem existsUnique_raw_polyFace :
    ∃! x ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ), rawF x = 0 := by
  have hc : cert.abar = abar := abar_eq.symm
  have hr : (0 : ℝ) < (Numbers.radiusQ : ℝ) := by norm_num [Numbers.radiusQ]
  have hg : ∀ k ∉ S, coeff g k = 0 := fun k hk => by
    rw [g_eq_forcing]
    exact forcing_supp (by norm_num) k hk
  have hY : ‖Fourier.PolynomialFace.G polyRowBound S μ tail_bdd cert.M sqPoly g cert.abar‖ ≤
      ((Numbers.Y0Q : ℚ) : ℝ) := by
    rw [G_eq]
    exact bounds.1
  have h := Fourier.PolynomialFace.existsUnique_rawF polyRowBound S μ tail_bdd cert.M sqPoly
    centreAction cert.hPM hg (duffing_ne_zero control_hN) hr hY cert.hZ₀ Z1_family
    (le_of_eq (lipschitzBoundK_sq_sub _ ‖cert.abar‖ (Numbers.radiusQ : ℝ))) le_rfl le_rfl
    norm_AX_le (Z₂ := ((360 : ℚ) : ℝ)) (le_of_eq (by push_cast; ring)) radii_360
  rw [hc] at h
  exact h

end FourierDuffing.Polynomial.Face

end
