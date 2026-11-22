import RadiiPolynomial.Examples.Fourier.Duffing.Combined.Algebra
import RadiiPolynomial.Examples.Fourier.Duffing.Combined.Numbers
import RadiiPolynomial.Examples.Fourier.Duffing.Certificate

/-!
# Book §10.1 Helmholtz–Duffing on the combined carrier: the certificate

The original Duffing data (`u'' + u'/10 + 4u − u² = cos t`, forcing `1/2` at `±1`, centre `ā`
and head matrix `M` on `|n| ≤ 10`) on the combined carrier `X = ℓ²_m(ℤ; ℂ)`,
`m_n = (6/5)^{|n|} (1 + |n|)²`, and the endpoint: the raw Fourier map `rawF` has a unique zero
`xC` in the closed ball of radius `3/10000` around `ā`. Neither the geometric zero nor the
polynomial-carrier zero enters.

The rational-leaf adapter `Certification/Fourier/Quadratic.lean` turns the leaf
`Numbers.combLeaf` into the head certificate `cert` of the Duffing family
`Applications/Fourier/Duffing.lean` at the weight `combWeight` (moderation `combModerate_raw`)
and its bounds (`QuadFourierLeafQ.cert_spec`). This file supplies the weight bridge
`weight_cast`, the forcing bridge `g_eq_forcing`, the tail factor `|μ₁₁|` of `Z₁`, the radii
inequality and the endpoint, the instance of `duffing_existsUnique` with the candidate `abar` and
the residual `rawF` of this file; the symbol bridge `duffing_eq_toC`, the tail-sum bound `T2_le`
and the control `(10 + 1)² > 4` are the carrier-free facts of
`Examples/Fourier/Duffing/Certificate.lean`, whose geometric forcing bridge `coeff_forcing_eq`
serves the comparison `coeff_g_eq_forcing`.
-/

open RadiiPolynomial.Fourier (cosineForcing coeff_cosineForcing)

open scoped DiscreteConvolution
open RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier.Quadratic (Cert G)
open RadiiPolynomial.WeightedLp.Bilateral (betaOf)
open RadiiPolynomial.Fourier.IkData RadiiPolynomial.Fourier.Duffing FourierDuffing.Numbers
open FourierDuffing.Certificate (control_hN duffing_eq_toC coeff_forcing_eq ν₆₅
  sq_norm_duffing_control T2_le)
open FourierDuffing.Polynomial (polyWeight)
open RadiiPolynomial.Certification.Fourier (toC toC_zero)

noncomputable section

namespace FourierDuffing.Combined.Certificate

abbrev S : Finset ℤ := headF 10
abbrev μ : ℤ → ℂ := duffing (1 / 10) 4

/-- The weight bridge `m n = wQ n`. -/
lemma weight_cast (n : ℤ) : combWeight n = (Numbers.wQ n : ℝ) := by
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [combWeight, Numbers.wQ, polyWeight, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat]
  rw [habs]

def head (v : ℤ → ℂ) : X := ∑ n ∈ S, single n (v n)
@[simp] lemma coeff_head (v : ℤ → ℂ) (n : ℤ) : coeff (head v) n = if n ∈ S then v n else 0 :=
  coeff_sum_single S v n

def abar : X := head (fun n => toC (leaf.abarQ n))
def g : X := head (fun n => toC (forcQ n))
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

/-- The candidate is the centre of the leaf. -/
lemma abar_eq : abar = Numbers.combLeaf.abar combWeight :=
  ext_coeff <| funext fun n => (coeff_abar n).trans (Numbers.combLeaf.coeff_abar n).symm

/-- The forcing is the family's forcing `c₃ b` at `c₃ = 1`. -/
lemma g_eq_forcing : g = cosineForcing 1 :=
  ext_coeff <| funext fun n => by
    rw [coeff_g, coeff_cosineForcing, RadiiPolynomial.Fourier.cosCoeff]
    simp only [forcQ]
    split_ifs
    · exact Complex.ext (by simp [c₃Q]) (by simp)
    · simpa using toC_zero

/-- **The certificate** of the combined carrier (the adapter's certificate of the leaf). -/
def cert : Cert S μ combModerate_raw :=
  Numbers.combLeaf.cert combModerate_raw Numbers.checks Numbers.chunk_checks weight_cast
    duffing_eq_toC

/-- **The bounds of the certificate** (the adapter's soundness theorem at the leaf): the `Y₀`
bound, the squared `Z₁` inequality at every tail factor `x` with `(x²)⁻¹ ≤ 100/1369021`, and the
squared `Z₂` inequality at `T2 = t2Q`. -/
theorem bounds :
    ‖G combModerate_raw S μ (summable_sq_tailSymbol_duffing_headF control_hN) cert.M
      (cosineForcing 1)
      cert.abar‖ ≤ ((Numbers.Y0Q : ℚ) : ℝ) ∧
    (∀ x : ℝ, (x ^ 2)⁻¹ ≤ ((tailInvSqQ : ℚ) : ℝ) →
      cert.H ^ 2 + (‖betaOf S cert.abar cert.abar_supp‖ / x) ^ 2 ≤ ((Numbers.Z1Q : ℚ) : ℝ) ^ 2) ∧
    4 * (cert.U ^ 2 + ((t2Q : ℚ) : ℝ)) ≤ ((Numbers.Z2Q : ℚ) : ℝ) ^ 2 ∧
    (0 : ℝ) ≤ ((Numbers.Z1Q : ℚ) : ℝ) ∧ (0 : ℝ) ≤ ((Numbers.Z2Q : ℚ) : ℝ) :=
  Numbers.combLeaf.cert_spec combModerate_raw Numbers.checks Numbers.chunk_checks weight_cast
    duffing_eq_toC (fun n => by rw [← g_eq_forcing, coeff_g]) (forcing_supp (by norm_num))
    (duffing_ne_zero control_hN) _

/-- **The `Z₁` hypothesis** in the endpoint's squared form (the tail factor `|μ₁₁|`,
`|μ₁₁|² = 1369021/100`). -/
theorem Z1_ok : cert.H ^ 2 + (‖betaOf S cert.abar cert.abar_supp‖ /
    ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖) ^ 2 ≤ ((Numbers.Z1Q : ℚ) : ℝ) ^ 2 :=
  bounds.2.1 _ (by
    rw [show (((10 : ℕ) : ℤ) + 1) = 11 by norm_num, sq_norm_duffing_control, tailInvSqQ]
    norm_num)

/-- **The radii inequality** at `radiusQ = 3/10000`. -/
theorem radii : generalRadiiPolynomial ((Numbers.Y0Q : ℚ) : ℝ) cert.Z₀ ((Numbers.Z1Q : ℚ) : ℝ)
    (fun _ => ((Numbers.Z2Q : ℚ) : ℝ)) (Numbers.radiusQ : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ Numbers.check_radii

/-- The raw Fourier map `F_n(x) = μ_n x_n − (x ⋆ x)_n − g_n`. -/
def rawF (x : X) (n : ℤ) : ℂ := μ n * coeff x n - (coeff x ⋆ᵣ₊ coeff x) n - coeff g n

/-- **Local coefficient existence and uniqueness on the combined carrier**: the Duffing existence
theorem `duffing_existsUnique` at the weight `combWeight` and the certificate `cert`, read at the
candidate `abar` (`abar_eq`) and the residual `rawF` (`g_eq_forcing`). -/
theorem existsUnique_raw : ∃! x ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ), rawF x = 0 := by
  obtain ⟨a, ⟨ha, hFa⟩, hu⟩ := duffing_existsUnique combModerate_raw control_hN cert
    (forcing_supp (by norm_num)) bounds.1 Z1_ok bounds.2.2.2.1 T2_le bounds.2.2.1
    bounds.2.2.2.2 (by norm_num [Numbers.radiusQ]) radii
  have hc : cert.abar = abar := abar_eq.symm
  have hr : ∀ x, rawF x = Fourier.Quadratic.rawF μ (cosineForcing 1) x := fun x => by
    rw [← g_eq_forcing]; rfl
  rw [hc] at ha hu
  exact ⟨a, ⟨ha, by rw [hr]; exact funext hFa⟩, fun z ⟨hz, hz0⟩ =>
    hu z ⟨hz, fun n => by rw [← hr, hz0]; rfl⟩⟩

/-- **The combined-carrier zero**: the unique zero of the raw Fourier map in the closed ball of
radius `3/10000` around `ā`. -/
def xC : X := existsUnique_raw.exists.choose

theorem xC_ball : xC ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ) :=
  existsUnique_raw.exists.choose_spec.1

theorem xC_zero : rawF xC = 0 := existsUnique_raw.exists.choose_spec.2

theorem unique_eq_xC (x : X) (hx : x ∈ Metric.closedBall abar (Numbers.radiusQ : ℝ))
    (hF : rawF x = 0) : x = xC :=
  existsUnique_raw.unique ⟨hx, hF⟩ existsUnique_raw.exists.choose_spec

/-- The forcing coefficients are those of the geometric forcing `b_{±1} = 1/2`. -/
theorem coeff_g_eq_forcing (n : ℤ) : coeff g n = coeff (cosineForcing 1 : Bilateral.X₂ ℂ ν₆₅) n :=
  (coeff_g n).trans (coeff_forcing_eq n).symm

end FourierDuffing.Combined.Certificate
