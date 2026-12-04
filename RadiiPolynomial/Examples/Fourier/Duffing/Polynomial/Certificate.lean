import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Algebra
import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Numbers
import RadiiPolynomial.Examples.Fourier.Duffing.Certificate

/-!
# Book §10.1 Helmholtz–Duffing on the polynomial carrier: the certificate

The original Duffing data (`u'' + u'/10 + 4u − u² = cos t`, forcing `1/2` at `±1`, centre `ā`
and head matrix `M` on `|n| ≤ 10`) on the physical polynomial carrier `X = ℓ²_m(ℤ; ℂ)`,
`m_n = (1 + |n|)²`, and the endpoint: the raw Fourier map `rawF` has a unique zero `xPoly` in the
closed ball of radius `1/10000` around `ā`.

The rational-leaf adapter `Certification/Fourier/Quadratic.lean` turns the leaf
`Numbers.polyLeaf` into the head certificate `cert` of the Duffing family
`Applications/Fourier/Duffing.lean` at the weight `polyWeight` (moderation `polyModerate_raw`)
and its bounds (`QuadFourierLeafQ.cert_spec`). This file supplies the weight bridge
`weight_cast`, the forcing bridge `g_eq_forcing`, the tail factor `|μ₁₁|` of `Z₁`, the radii
inequality and the endpoint, the instance of `duffing_existsUnique` with the candidate `abar` and
the residual `rawF` of this file; the symbol bridge, the tail-sum bound `T2_le` and the control
`(10 + 1)² > 4` are the carrier-free facts of `Examples/Fourier/Duffing/Certificate.lean`. The
symbol `β = 2ā`, its action `LB`, the coherence `two_polyProd` with the product `polyProd` and the
bound of record `norm_beta` are consumed by the eigenpair certificate.
-/

open RadiiPolynomial.Fourier (cosineForcing coeff_cosineForcing)

open scoped DiscreteConvolution
open RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier.Quadratic (Cert G)
open RadiiPolynomial.WeightedLp.Bilateral (betaOf)
open RadiiPolynomial.Fourier.IkData RadiiPolynomial.Fourier.Duffing FourierDuffing.Numbers
open FourierDuffing.Certificate (control_hN duffing_eq_toC sq_norm_duffing_control T2_le)
open RadiiPolynomial.Certification.Fourier (toC toC_zero mem_idx idx reim)

noncomputable section

namespace FourierDuffing.Polynomial.Certificate

abbrev E := WeightedScalar ℂ polyWeight
abbrev S : Finset ℤ := headF 10
abbrev Band : Finset ℤ := headF 7
abbrev μ : ℤ → ℂ := duffing (1 / 10) 4

/-- The weight bridge `m n = weightQ n`. -/
lemma weight_cast (n : ℤ) : polyWeight n = (Numbers.weightQ n : ℝ) := by
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [polyWeight, Numbers.weightQ, Rat.cast_pow, Rat.cast_add, Rat.cast_one,
    Rat.cast_natCast]
  rw [habs]

def head (v : ℤ → ℂ) : X := ∑ n ∈ S, single n (v n)
@[simp] lemma coeff_head (v : ℤ → ℂ) (n : ℤ) : coeff (head v) n = if n ∈ S then v n else 0 :=
  coeff_sum_single S v n

def abar : X := head (fun n => toC (leaf.abarQ n))
def g : X := head (fun n => toC (forcQ n))
lemma abar_supp : ∀ n ∉ S, coeff abar n = 0 := fun n hn => by simp [abar, coeff_head, hn]
lemma coeff_abar (n : ℤ) : coeff abar n = toC (leaf.abarQ n) := by
  rw [abar, coeff_head]
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn, leaf.abarQ_eq_zero hn, toC_zero]
lemma coeff_g (n : ℤ) : coeff g n = toC (forcQ n) := by
  rw [g, coeff_head]
  by_cases hn : n ∈ S
  · simp [hn]
  · have hn' := mt Finset.mem_Icc.mpr hn
    have h1 : n ≠ 1 := by intro h; subst n; norm_num at hn'
    have h2 : n ≠ -1 := by intro h; subst n; norm_num at hn'
    simp [hn, forcQ, h1, h2, toC_zero]

def β : lpOneAlg ℤ E := ofRaw (fun n => 2 * coeff abar n)
  (summable_of_ne_finset_zero (s := S) fun n hn => by
    simp [abar_supp n hn])
@[simp] lemma raw_β : rawSymbol β = fun n => 2 * coeff abar n := rawSymbol_ofRaw _ _
def LB : X →L[ℂ] X := symbolAction₀ (p := 2) polyModerate β
lemma band_beta : ∀ n ∉ Band, rawSymbol β n = 0 := fun n hn => by
  change 2 * coeff abar n = 0
  rw [coeff_abar]
  by_cases hs : n ∈ idx 10
  · have h7 : 7 < |n| := lt_abs.mpr (by rw [Finset.mem_Icc] at hn; omega)
    rw [checks.2.1 n hs h7, toC_zero, mul_zero]
  · rw [leaf.abarQ_eq_zero (fun h => hs (mem_idx.mpr (Finset.mem_Icc.mp h))), toC_zero, mul_zero]

/-- The derivative at the centre through the coherence of the product with the symbol action:
`2 ā ⋆ h = L_β h`, `β = 2ā`. -/
lemma two_polyProd (h : X) : (2 : ℂ) • polyProd abar h = LB h := by
  have hb : rawSymbol β = coeff ((2 : ℂ) • abar) := by
    funext n
    simp only [raw_β, coeff_smul, Pi.smul_apply, smul_eq_mul]
  have heq := convCLM_eq_symbolAction₀ polyRowBound polyModerate hb h
  simpa only [map_smul, smul_apply, LB] using heq

/-- The normalized entry against its rational majorant at the polynomial weight (the adapter's
`weighted_le_reim` at `weight_cast`). -/
lemma weighted_le_reim (z : ℚ × ℚ) (i j : ℤ) :
    ‖toC z‖ * polyWeight i / polyWeight j ≤
      ((reim z * Numbers.weightQ i / Numbers.weightQ j : ℚ) : ℝ) :=
  RadiiPolynomial.Certification.Fourier.weighted_le_reim weight_cast z i j

/-- The candidate is the centre of the leaf. -/
lemma abar_eq : abar = Numbers.polyLeaf.abar polyWeight :=
  ext_coeff <| funext fun n => (coeff_abar n).trans (Numbers.polyLeaf.coeff_abar n).symm

/-- The symbol norm `‖2ā‖` against its bound of record `betaQ` (the adapter's `norm_beta_le` and
`Numbers.check_beta`). -/
lemma norm_beta : ‖β‖ ≤ (Numbers.betaQ : ℝ) := by
  have h : β = betaOf S abar abar_supp := rfl
  simp only [h, abar_eq]
  exact (Numbers.polyLeaf.norm_beta_le weight_cast).trans (by exact_mod_cast Numbers.check_beta)

/-- The forcing is the family's forcing `c₃ b` at `c₃ = 1`. -/
lemma g_eq_forcing : g = cosineForcing 1 :=
  ext_coeff <| funext fun n => by
    rw [coeff_g, coeff_cosineForcing, RadiiPolynomial.Fourier.cosCoeff]
    simp only [forcQ]
    split_ifs
    · exact Complex.ext (by simp [c₃Q]) (by simp)
    · simpa using toC_zero

/-- **The certificate** of the polynomial carrier (the adapter's certificate of the leaf). -/
def cert : Cert S μ polyModerate_raw :=
  Numbers.polyLeaf.cert polyModerate_raw Numbers.checks Numbers.chunk_checks weight_cast
    duffing_eq_toC

/-- **The bounds of the certificate** (the adapter's soundness theorem at the leaf): the `Y₀`
bound, the squared `Z₁` inequality at every tail factor `x` with `(x²)⁻¹ ≤ 100/1369021`, and the
squared `Z₂` inequality at `T2 = t2Q`. -/
theorem bounds :
    ‖G polyModerate_raw S μ (summable_sq_tailSymbol_duffing_headF control_hN) cert.M
      (cosineForcing 1)
      cert.abar‖ ≤ ((Numbers.Y0Q : ℚ) : ℝ) ∧
    (∀ x : ℝ, (x ^ 2)⁻¹ ≤ ((tailInvSqQ : ℚ) : ℝ) →
      cert.H ^ 2 + (‖betaOf S cert.abar cert.abar_supp‖ / x) ^ 2 ≤ ((Numbers.Z1Q : ℚ) : ℝ) ^ 2) ∧
    4 * (cert.U ^ 2 + ((t2Q : ℚ) : ℝ)) ≤ ((Numbers.Z2Q : ℚ) : ℝ) ^ 2 ∧
    (0 : ℝ) ≤ ((Numbers.Z1Q : ℚ) : ℝ) ∧ (0 : ℝ) ≤ ((Numbers.Z2Q : ℚ) : ℝ) :=
  Numbers.polyLeaf.cert_spec polyModerate_raw Numbers.checks Numbers.chunk_checks weight_cast
    duffing_eq_toC (fun n => by rw [← g_eq_forcing, coeff_g]) (forcing_supp (by norm_num))
    (duffing_ne_zero control_hN) _

/-- **The `Z₁` hypothesis** in the endpoint's squared form (the tail factor `|μ₁₁|`,
`|μ₁₁|² = 1369021/100`). -/
theorem Z1_ok : cert.H ^ 2 + (‖betaOf S cert.abar cert.abar_supp‖ /
    ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖) ^ 2 ≤ ((Numbers.Z1Q : ℚ) : ℝ) ^ 2 :=
  bounds.2.1 _ (by
    rw [show (((10 : ℕ) : ℤ) + 1) = 11 by norm_num, sq_norm_duffing_control, tailInvSqQ]
    norm_num)

/-- **The radii inequality** at `radiusQ = 1/10000`. -/
theorem radii : generalRadiiPolynomial ((Numbers.Y0Q : ℚ) : ℝ) cert.Z₀ ((Numbers.Z1Q : ℚ) : ℝ)
    (fun _ => ((Numbers.Z2Q : ℚ) : ℝ)) (Numbers.radiusQ : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ Numbers.check_radii

/-- The raw Fourier map `F_n(x) = μ_n x_n − (x ⋆ x)_n − g_n`. -/
def rawF (x : X) (n : ℤ) : ℂ := μ n * coeff x n - (coeff x ⋆ᵣ₊ coeff x) n - coeff g n

/-- **Local coefficient existence and uniqueness on the polynomial carrier**: the Duffing
existence theorem `duffing_existsUnique` at the weight `polyWeight` and the certificate `cert`,
read at the candidate `abar` (`abar_eq`) and the residual `rawF` (`g_eq_forcing`). -/
theorem existsUnique_raw : ∃! x ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ), rawF x = 0 := by
  obtain ⟨a, ⟨ha, hFa⟩, hu⟩ := duffing_existsUnique polyModerate_raw control_hN cert
    (forcing_supp (by norm_num)) bounds.1 Z1_ok bounds.2.2.2.1 T2_le bounds.2.2.1
    bounds.2.2.2.2 (by norm_num [Numbers.radiusQ]) radii
  have hc : cert.abar = abar := abar_eq.symm
  have hr : ∀ x, rawF x = Fourier.Quadratic.rawF μ (cosineForcing 1) x := fun x => by
    rw [← g_eq_forcing]; rfl
  rw [hc] at ha hu
  exact ⟨a, ⟨ha, by rw [hr]; exact funext hFa⟩, fun z ⟨hz, hz0⟩ =>
    hu z ⟨hz, fun n => by rw [← hr, hz0]; rfl⟩⟩

/-- **The polynomial-carrier zero**: the unique zero of the raw Fourier map in the closed ball of
radius `1/10000` around `ā`. -/
def xPoly : X := existsUnique_raw.exists.choose

theorem xPoly_ball : xPoly ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ) :=
  existsUnique_raw.exists.choose_spec.1

theorem xPoly_zero : rawF xPoly = 0 := existsUnique_raw.exists.choose_spec.2

theorem unique_eq_xPoly (x : X) (hx : x ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ))
    (hF : rawF x = 0) : x = xPoly :=
  existsUnique_raw.unique ⟨hx, hF⟩ existsUnique_raw.exists.choose_spec

/-- **Uniqueness in the larger ball**: every zero of the raw Fourier map in the closed ball of
radius `uniquenessRadiusQ = 1/100` around `ā` is `xPoly`. The stored theorem
`duffing_existsUnique` is applied at the second radius (`check_uniqueness_radii`); `xPoly` lies in
the smaller ball of radius `radiusQ = 1/10000`. -/
theorem unique_eq_xPoly_on_larger_ball (x : X)
    (hx : x ∈ Metric.closedBall abar (Numbers.uniquenessRadiusQ : ℝ)) (hF : rawF x = 0) :
    x = xPoly := by
  have hu : ∃! x ∈ Metric.closedBall abar (Numbers.uniquenessRadiusQ : ℝ), rawF x = 0 := by
    obtain ⟨a, ⟨ha, hFa⟩, hu⟩ := duffing_existsUnique polyModerate_raw control_hN cert
      (forcing_supp (by norm_num)) bounds.1 Z1_ok bounds.2.2.2.1 T2_le bounds.2.2.1
      bounds.2.2.2.2 (by norm_num [Numbers.uniquenessRadiusQ])
      (generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ Numbers.check_uniqueness_radii)
    have hc : cert.abar = abar := abar_eq.symm
    have hr : ∀ x, rawF x = Fourier.Quadratic.rawF μ (cosineForcing 1) x := fun x => by
      rw [← g_eq_forcing]; rfl
    rw [hc] at ha hu
    exact ⟨a, ⟨ha, by rw [hr]; exact funext hFa⟩, fun z ⟨hz, hz0⟩ =>
      hu z ⟨hz, fun n => by rw [← hr, hz0]; rfl⟩⟩
  exact hu.unique ⟨hx, hF⟩ ⟨Metric.closedBall_subset_closedBall
    (show (Numbers.radiusQ : ℝ) ≤ (Numbers.uniquenessRadiusQ : ℝ) by
      norm_num [Numbers.radiusQ, Numbers.uniquenessRadiusQ]) xPoly_ball, xPoly_zero⟩

end FourierDuffing.Polynomial.Certificate
