import RadiiPolynomial.Applications.Fourier.DuffingMonomial
import RadiiPolynomial.Examples.Fourier.Duffing.Certificate
import RadiiPolynomial.Examples.Fourier.Duffing.Cubic.Numbers

/-!
# Cubic Duffing on `ℓ²_{6/5}`: the numerical closure

The concrete certificate at a rational centre for the cubic Duffing equation
`u'' + u'/10 + 4u − u³ = cos t`, head `N = 10`, `ν = 6/5`, and the endpoint: the raw Fourier map
`F_n(a) = (−n² + i n/10 + 4) aₙ − (a ⋆ a ⋆ a)ₙ − bₙ`, `b_{±1} = 1/2`, has a unique zero in the
closed ball of radius `1/250000` around the candidate `ā` in `ℓ²_{6/5}`.

The candidate, the head matrix, the fibre-sum bounds and the constants are the rational leaf
`leaf` of `Examples/Fourier/Duffing/Cubic/Numbers.lean` (generated). The rational-leaf adapter
`Certification/Fourier/Monomial.lean` turns it into the head certificate `cert` of the Fourier
family of degree three (`Applications/Fourier/Monomial.lean`) and its bounds
(`MonoFourierLeafQ.cert_spec`). This file supplies the bridges of the instance (the weight
`ν = 6/5`, the symbol and forcing mirrors, shared with the quadratic Duffing certificate
`Examples/Fourier/Duffing/Certificate.lean`), the fibre sums `S₃(n)` of the geometric weight
(`hasSum_fibreRatioSq_geom_three`) against the leaf's exact values, the tail bound of degree
three (`norm_tailSymbol_duffing_mul_sqrt_le_geom_three`, `κ = 117/11`) with its squared
constant, the radii inequality at `r₀ = 1/250000` with the curvature `3 K (2ρ + r)`, and the
endpoint, the concrete instance of `DuffingMonomial.duffing_existsUnique`.
-/

open RadiiPolynomial.Fourier (cosineForcing)

open scoped ENNReal NNReal

noncomputable section

namespace FourierDuffing.Cubic.Certificate

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.IkData RadiiPolynomial.Fourier.Monomial
  RadiiPolynomial.Certification.Fourier RadiiPolynomial.Certification.Fourier.Monomial
  FourierDuffing.Cubic.Numbers
open RadiiPolynomial.Fourier.Duffing (duffing duffing_ne_zero)
open RadiiPolynomial.Fourier.DuffingMonomial (duffing_existsUnique
  norm_tailSymbol_duffing_mul_sqrt_le_geom_three)
open FourierDuffing.Certificate (ν₆₅ coe_ν₆₅ control_hN sq_norm_duffing_control hg_data)
open FourierDuffing.Numbers (tailInvSqQ)

/-! ### A. The instance data -/

section Objects

/-- `ν = 6/5` satisfies `1 < ν`. -/
theorem one_lt_ν₆₅ : 1 < (ν₆₅ : ℝ) := by
  rw [coe_ν₆₅]
  norm_num

/-- The weight bridge `ν^|n| = wQ n` (the weight mirror of the quadratic Duffing data). -/
theorem hw (n : ℤ) : (ν₆₅ : ℝ) ^ n.natAbs = (leaf.wQ n : ℝ) := FourierDuffing.Certificate.hw n

/-- **The candidate** `ā = J_F (ā_n)` on the head `|n| ≤ 10`. -/
def abar : X₂ ℂ ν₆₅ := leaf.abar _

/-- The symbol bridge: the Duffing symbol at `(1/10, 4)` is the mirror `muQ`. -/
theorem duffing_eq_toC (n : ℤ) : duffing (1 / 10) 4 n = toC (leaf.muQ n) :=
  FourierDuffing.Certificate.duffing_eq_toC n

/-- The forcing bridge: the forcing at `c₃ = 1` is the mirror `forcQ`. -/
theorem coeff_forcing_eq (n : ℤ) : coeff (cosineForcing 1 : X₂ ℂ ν₆₅) n = toC (leaf.forcQ n) :=
  FourierDuffing.Certificate.coeff_forcing_eq n

end Objects

/-! ### B. The fibre sums and the tail bound -/

section Fibres

/-- **The fibre sums are finite**: `S₃(n) = ∑' k, fibreRatioSq (ν^|·|) 3 n k` converges for
every `n` (`hasSum_fibreRatioSq_geom_three`, `1 < ν`). -/
theorem hS (n : ℤ) : Summable (fibreRatioSq (fun k : ℤ => (ν₆₅ : ℝ) ^ k.natAbs) 3 n) :=
  (hasSum_fibreRatioSq_geom_three one_lt_ν₆₅ n).summable

/-- The geometric fibre sum of degree three at `ν = 6/5` is the leaf's exact value `sQ n`. -/
theorem geomFibreSum₃_eq_sQ (n : ℤ) : geomFibreSum₃ (ν₆₅ : ℝ) n.natAbs = (leaf.sQ n : ℝ) := by
  show _ = ((sQ n : ℚ) : ℝ)
  rw [coe_ν₆₅, geomFibreSum₃, sQ]
  push_cast
  ring

/-- **The fibre-sum bridge** `S₃(n) ≤ sQ n` on the head (with equality). -/
theorem hsQ : ∀ n ∈ headF leaf.N,
    ∑' k, fibreRatioSq (fun k : ℤ => (ν₆₅ : ℝ) ^ k.natAbs) (leaf.e + 1) n k ≤ leaf.sQ n :=
  fun n _ => ((hasSum_fibreRatioSq_geom_three one_lt_ν₆₅ n).tsum_eq.trans
    (geomFibreSum₃_eq_sQ n)).le

/-- The tail constant `T = √S₃(11) / (κ · 11)`, `κ = 11 − 4/11 = 117/11`. -/
def tailT : ℝ :=
  √(geomFibreSum₃ (ν₆₅ : ℝ) (((10 : ℕ) : ℝ) + 1)) /
    ((((10 : ℕ) : ℝ) + 1 - 4 / (((10 : ℕ) : ℝ) + 1)) * (((10 : ℕ) : ℝ) + 1))

/-- **The tail bound** `‖τₙ‖ √S₃(n) ≤ T` for every `n` (the geometric tail corollary of degree
three at `N = 10`, `c₂ = 4`, `−132 ≤ 4 < 121`). -/
theorem hT (n : ℤ) :
    ‖tailSymbol ((headF 10 : Finset ℤ) : Set ℤ) (duffing (1 / 10) 4) n‖ *
      √(∑' k, fibreRatioSq (fun k : ℤ => (ν₆₅ : ℝ) ^ k.natAbs) 3 n k) ≤ tailT :=
  norm_tailSymbol_duffing_mul_sqrt_le_geom_three one_lt_ν₆₅ control_hN (by norm_num) n

/-- **The squared tail constant** `T² = S₃(11)/(117/11 · 11)² = T2c = 5979797/684816561`. -/
theorem tailT_sq : tailT ^ 2 = (T2c : ℝ) := by
  rw [tailT, div_pow, Real.sq_sqrt (by rw [coe_ν₆₅, geomFibreSum₃]; norm_num), coe_ν₆₅,
    geomFibreSum₃, T2c]
  norm_num

end Fibres

/-! ### C. The certificate, its bounds and the radii -/

section Bounds

/-- **The certificate** of degree three at `c = (1/10, 4, 1)`, `N = 10`, `ν = 6/5` (the
adapter's certificate of the leaf). -/
def cert : Cert (headF 10) (duffing (1 / 10) 4) (geomSubmul ν₆₅) 2 :=
  leaf.cert (geomSubmul ν₆₅) checks chunk_checks hw duffing_eq_toC hsQ

/-- **The bounds of the certificate** (the adapter's soundness theorem at the leaf): the `Y₀`
bound, the squared `Z₁` inequality at every tail factor `x` with `(x²)⁻¹ ≤ 100/1369021`, the
inequality `U² + t² ≤ Kc²` at every `t` with `t² ≤ T2c`, the centre radius and the
nonnegativity of `Z1c` and `Kc`. -/
theorem bounds :
    ‖G hS (headF 10) (duffing (1 / 10) 4) hT cert.M (cosineForcing 1) cert.abar‖ ≤ ((Y0c : ℚ) : ℝ) ∧
    (∀ x : ℝ, (x ^ 2)⁻¹ ≤ ((tailInvSqQ : ℚ) : ℝ) →
      cert.H ^ 2 + (‖centreSymbol (headF 10) cert.abar cert.abar_supp 2‖ / x) ^ 2 ≤
        ((Z1c : ℚ) : ℝ) ^ 2) ∧
    (∀ t : ℝ, t ^ 2 ≤ ((T2c : ℚ) : ℝ) → cert.U ^ 2 + t ^ 2 ≤ ((Kc : ℚ) : ℝ) ^ 2) ∧
    ‖cert.abar‖ ≤ ((rhoC : ℚ) : ℝ) ∧ (0 : ℝ) ≤ ((Z1c : ℚ) : ℝ) ∧ (0 : ℝ) ≤ ((Kc : ℚ) : ℝ) :=
  leaf.cert_spec (geomSubmul ν₆₅) checks chunk_checks hw duffing_eq_toC hsQ coeff_forcing_eq
    hg_data (duffing_ne_zero control_hN) hS hT

/-- **The `Z₁` hypothesis** in the endpoint's squared form (the tail factor `|μ₁₁|`,
`|μ₁₁|² = 1369021/100`). -/
theorem Z1_ok : cert.H ^ 2 + (‖centreSymbol (headF 10) cert.abar cert.abar_supp 2‖ /
    ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖) ^ 2 ≤ ((Z1c : ℚ) : ℝ) ^ 2 :=
  bounds.2.1 _ (by
    rw [show (((10 : ℕ) : ℤ) + 1) = 11 by norm_num, sq_norm_duffing_control, tailInvSqQ]
    norm_num)

/-- **The `K` hypothesis** `U² + T² ≤ Kc²` at the tail constant `T`. -/
theorem K_ok : cert.U ^ 2 + tailT ^ 2 ≤ ((Kc : ℚ) : ℝ) ^ 2 :=
  bounds.2.2.1 _ tailT_sq.le

/-- **The radii inequality at `r₀ = 1/250000`** with the curvature
`Z₂(r) = 3 Kc H₂(rhoC + r, rhoC) = 3 Kc (2 rhoC + r)`. -/
theorem radii_r0 :
    generalRadiiPolynomial ((Y0c : ℚ) : ℝ) ((Z0c : ℚ) : ℝ) ((Z1c : ℚ) : ℝ)
      (fun r => ((2 + 1 : ℕ) : ℝ) * ((Kc : ℚ) : ℝ) * powDivDiff (((rhoC : ℚ) : ℝ) + r)
        ((rhoC : ℚ) : ℝ) 2) (1 / 250000) < 0 := by
  have h := generalRadiiPolynomial_powDivDiff_neg_of_Q 2 Y0c Z0c Z1c Kc rhoC r0 check_radii_r0
  rwa [show ((r0 : ℚ) : ℝ) = 1 / 250000 by rw [r0]; norm_num] at h

end Bounds

/-! ### D. The endpoint -/

section Endpoints

/-- **THE ENDPOINT** (the cubic Duffing equation at `c = (1/10, 4, 1)` on `ℓ²_{6/5}` at the
rational centre): the raw Fourier map `F_n(a) = (−n² + i n/10 + 4) aₙ − (a ⋆ a ⋆ a)ₙ − bₙ` has
a unique zero in the closed ball of radius `1/250000` around `ā`. -/
theorem duffing_cubic_l2_existsUnique :
    ∃! a, a ∈ Metric.closedBall abar (1 / 250000) ∧
      ∀ n : ℤ, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) a n = 0 :=
  duffing_existsUnique (geomSubmul ν₆₅) control_hN hS cert hg_data hT bounds.1 Z1_ok
    bounds.2.2.2.2.1 K_ok bounds.2.2.2.2.2 bounds.2.2.2.1 (by norm_num) radii_r0

end Endpoints

end FourierDuffing.Cubic.Certificate

end
