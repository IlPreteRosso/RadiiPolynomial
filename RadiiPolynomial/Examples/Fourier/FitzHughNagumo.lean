import RadiiPolynomial.Certification.Fourier.System.Certify

/-!
# A small forced FitzHugh–Nagumo traveling-wave profile

The underlying unforced PDE is the FitzHugh–Nagumo system in Carter, de Rijk and Sandstede,
“Stability of traveling pulses with oscillatory tails in the FitzHugh–Nagumo system”, author
manuscript 29 March 2016, equation (1.1), p. 1:
https://www.math.kit.edu/iana2/~rijk/media/cdrs_stabfhn.pdf

Here the coordinate is z=x+t, the recovery/relaxation parameter and recovery coefficient are
one, and the threshold is 1/2. We add a signed profile forcing ε cos(z). Thus ε below denotes
forcing amplitude, not the recovery parameter of that source. The certified periodic profiles
satisfy u″-u′+u(u-1/2)(1-u)-w+ε cos(z)=0 and w′=u-w. No pulse or stability claim is made.

For |ε|≤1/512, the rational record `fhn` of the Fourier polynomial systems
(`Certification/Fourier/System`: empty head, zero centre, no row mix) and its two decided
predicates give a unique original Fourier coefficient zero in the maximum of two unit-weight
complex ℓ¹ balls of radius 1/32 about zero (`existsUnique_original`). The record's real return
`exists_real_solution`, on the same witness, gives real periodic profiles, with two derivatives
for u and one for w (`exists_periodic_solution`). The file has four parts after the problem:
the record literal, the two decisions, the bindings of the record's objects to the example's
own (centre, radius, parameter range, symbol, rows, forcing) with the coefficient endpoint,
and the physical return to the literal equations.
-/

open scoped DiscreteConvolution Matrix
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier
open RadiiPolynomial.Certification.Fourier.System (SystemFourierLeafQ windowInvOfArray
  realRealization_coeff_toX)
noncomputable section
namespace FourierFitzHughNagumo

/-! ### The problem -/

/-- The constant Fourier weight for the unweighted species space. -/
abbrev unitW : ℤ → ℝ := unitWeight
/-- Complex scalar fibres with the unit weight. -/
abbrev E := WeightedScalar ℂ unitW
/-- The full bilateral complex ℓ¹ species space. -/
abbrev X := WeightedLp ℤ E 1
/-- Two species with the maximum of their ℓ¹ norms. -/
abbrev V := Fin 2 → X

/-- The first-order recovery symbol. -/
def z (n : ℤ) : ℂ := 1 + Complex.I * n
/-- The second-order activator symbol, including drift and linear reaction. -/
def a (n : ℤ) : ℂ := -(n : ℂ)^2 - Complex.I * n - 1/2
/-- The original coupled profile symbol in the exp(i*n*t) convention. -/
def μ (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := !![a n,-1;-1,z n]

/-- The polynomial subtracted by SYS is u³-(3/2)u². -/
def rate : CompPoly 2 :=
  .sub (.mul (.mul (.X 0) (.X 0)) (.X 0)) (.smul (3/2) (.mul (.X 0) (.X 0)))
/-- Only the activator equation carries the cubic polynomial rate. -/
def f : Fin 2 → CompPoly 2 := ![rate, .C 0]
/-- SYS subtracts the negative signed cosine forcing in the activator equation. -/
def g (ε : ℝ) : V := ![-cosineForcing ε, 0]
/-- The original unsummed profile residual, without equation-row mixing. -/
abbrev raw (ε : ℝ) := PolynomialSystem.rawF μ f (g ε)

/-- The original, unsummed Fourier coefficient equations of the two profiles. -/
def originalEquations (ε : ℝ) (v : V) : Prop := ∀ n : ℤ,
    (-(n : ℂ)^2 - Complex.I*n - 1/2) * coeff (v 0) n - coeff (v 1) n -
      ((coeff (v 0) ⋆ᵣ₊ coeff (v 0)) ⋆ᵣ₊ coeff (v 0)) n +
      (3/2 : ℂ) * (coeff (v 0) ⋆ᵣ₊ coeff (v 0)) n + (ε : ℂ) * cosCoeff n = 0 ∧
    -coeff (v 0) n + (1 + Complex.I*n) * coeff (v 1) n = 0
/-- The real Fourier profile of a certified species. -/
def profile (v : V) (j : Fin 2) : ℝ → ℝ := realRealization (coeff (v j))

/-! ### Data -/

/-- **The rational record** of the problem: empty head, zero centre, no row mix, the exact
inverses of the symbol at `|n| < 3`, and the constants of the radii polynomial at radius `1/32`. -/
def fhn : SystemFourierLeafQ 2 1 where
  head := none
  second := ![true, false]
  c₀ := !![-1 / 2, -1; -1, 1]
  c₁ := !![-1, 0; 0, 1]
  c₂ := !![1, 0; 0, 0]
  terms := ![rate]
  rows := !![1; 0]
  S := 1
  Sinv := 1
  g₀ := fun _ => ⟨[]⟩
  g₁ := ![⟨[(1, ⟨-1 / 2, 0⟩), (-1, ⟨-1 / 2, 0⟩)]⟩, ⟨[]⟩]
  epsBar := 1 / 512
  centre := fun _ => ⟨[]⟩
  Mh := fun _ _ _ _ => (0, 0)
  N₁ := 3
  Dinv := windowInvOfArray 3
    #[#[#[(-94/493, -32/493), (-6/493, -44/493)], #[(-6/493, -44/493), (115/493, 186/493)]],
      #[#[(-8/17, -2/17), (-3/17, -5/17)], #[(-3/17, -5/17), (19/34, 9/34)]],
      #[#[(-2/3, 0), (-2/3, 0)], #[(-2/3, 0), (1/3, 0)]],
      #[#[(-8/17, 2/17), (-3/17, 5/17)], #[(-3/17, 5/17), (19/34, -9/34)]],
      #[#[(-94/493, 32/493), (-6/493, 44/493)], #[(-6/493, 44/493), (115/493, -186/493)]]]
  Pinv := 1
  x := ![13 / 18, 4 / 9]
  θ := 13 / 18
  w := 0
  wRes := 1
  bZ₀ := fun _ _ => 0
  bZ₁ := fun _ _ => 0
  bΛ := ![![2 / 3, 2 / 3], ![2 / 3, 13 / 15]]
  β := fun _ => 0
  Y₀ := 53 / 52224
  Z₀ := 0
  Z₁ := 0
  Z₂ := 5
  Λ := 23 / 15
  Nvar := 99 / 1024
  r₀ := 1 / 32

/-! ### Decisions -/

/-- The combination and producer checks of the record hold. -/
theorem fhn_checks : fhn.Checks := by decide +kernel

/-- The mass checks of the record hold: column masses, defect rows and centre norms. -/
theorem fhn_chunkChecks : fhn.ChunkChecks := by decide +kernel

/-! ### Bindings and the coefficient endpoint -/

/-- The record's centre is the zero pair. -/
theorem xBar_eq : fhn.xBar = 0 := by
  funext i
  refine ext_coeff (funext fun n => ?_)
  simp [SystemFourierLeafQ.coeff_xBar, fhn]

/-- The record's radius is `1/32`. -/
theorem r₀_eq : ((fhn.r₀ : ℚ) : ℝ) = 1 / 32 := by
  norm_num [fhn]

/-- The example's parameter range lies in the record's. -/
theorem epsBar_le {ε : ℝ} (he : |ε| ≤ 1 / 512) : |ε| ≤ (fhn.epsBar : ℝ) := by
  norm_num [fhn]
  exact he

/-- The record's original symbol is the example's symbol. -/
theorem μ_eq : fhn.μ = μ := by
  funext n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SystemFourierLeafQ.μ_apply, μ, a, z, fhn] <;> ring

/-- The record's generated rows evaluate as the example's rows. -/
theorem rawEval_f (c : Fin 2 → ℤ → ℂ) (i : Fin 2) (n : ℤ) :
    PolynomialFace.rawEval (fhn.f i) c n = PolynomialFace.rawEval (f i) c n := by
  rw [SystemFourierLeafQ.rawEval_f]
  fin_cases i <;> simp [fhn, f, PolynomialFace.rawEval]

/-- The record's forcing has the coefficients of the example's forcing. -/
theorem coeff_g_eq (ε : ℝ) (i : Fin 2) (n : ℤ) : coeff (fhn.g ε i) n = coeff (g ε i) n := by
  rw [SystemFourierLeafQ.coeff_g]
  fin_cases i <;> by_cases h1 : n = 1 <;> by_cases h2 : n = -1 <;>
    simp [fhn, g, cosCoeff, h1, h2] <;> first | omega | ring

/-- The record's original residual is the example's residual. -/
theorem rawF_eq (ε : ℝ) (v : V) :
    PolynomialSystem.rawF fhn.μ fhn.f (fhn.g ε) v = raw ε v :=
  congrFun (PolynomialSystem.rawF_congr μ_eq (fun l c n => rawEval_f c l n) (coeff_g_eq ε)) v

/-- The raw residual components have exactly the original nonlinear coefficient expressions. -/
lemma raw_components (ε : ℝ) (v : V) (n : ℤ) :
    raw ε v 0 n = (-(n : ℂ)^2 - Complex.I*n - 1/2) * coeff (v 0) n - coeff (v 1) n -
      ((coeff (v 0) ⋆ᵣ₊ coeff (v 0)) ⋆ᵣ₊ coeff (v 0)) n +
      (3/2 : ℂ) * (coeff (v 0) ⋆ᵣ₊ coeff (v 0)) n + (ε : ℂ) * cosCoeff n ∧
    raw ε v 1 n = -coeff (v 0) n + (1 + Complex.I*n) * coeff (v 1) n := by
  constructor
  · simp [raw, PolynomialSystem.rawF, μ, a, f, rate, g, Fin.sum_univ_two,
      PolynomialFace.rawEval, coeff_cosineForcing]
    ring
  · simp [raw, PolynomialSystem.rawF, μ, z, f, g, Fin.sum_univ_two, PolynomialFace.rawEval]
/-- The literal original coefficient equations are exactly the raw zero equation. -/
lemma originalEquations_iff (ε : ℝ) (v : V) : originalEquations ε v ↔ raw ε v = 0 := by
  constructor
  · intro h
    funext i n
    obtain ⟨e0,e1⟩ := raw_components ε v n
    fin_cases i
    · exact e0.trans (h n).1
    · exact e1.trans (h n).2
  · intro h n
    obtain ⟨e0,e1⟩ := raw_components ε v n
    exact ⟨e0.symm.trans (congrFun (congrFun h 0) n), e1.symm.trans (congrFun (congrFun h 1) n)⟩

/-- The record's certificate gives a unique original coefficient zero in the maximum ℓ¹ ball. -/
theorem existsUnique_original (ε : ℝ) (he : |ε| ≤ 1/512) :
    ∃! a ∈ closedBall (0 : V) (1/32), raw ε a = 0 := by
  have h := fhn.existsUnique fhn_checks fhn_chunkChecks ε (epsBar_le he)
  rw [xBar_eq, r₀_eq] at h
  simpa only [rawF_eq] using h

/-! ### The physical return -/

/-- The record's activator forcing realizes the negative signed cosine. -/
lemma real_forcing_zero (ε t : ℝ) : realRealization (coeff (fhn.g ε 0)) t = -ε * Real.cos t := by
  rw [SystemFourierLeafQ.realRealization_g, realRealization_coeff_toX, realRealization_coeff_toX]
  simp [fhn]
  ring
/-- The record's recovery forcing is zero. -/
lemma real_forcing_one (ε t : ℝ) : realRealization (coeff (fhn.g ε 1)) t = 0 := by
  rw [SystemFourierLeafQ.realRealization_g, realRealization_coeff_toX, realRealization_coeff_toX]
  simp [fhn]

/-- For real `ε` with `|ε| ≤ 1/512`, there is a coefficient pair `v` with `‖v‖ ≤ 1/32`
in the maximum of the two unit-weight complex `ℓ¹` norms. Its real, `2π`-periodic profiles
`u = profile v 0` and `w = profile v 1` satisfy
`u'' - u' + u (u - 1/2) (1 - u) - w + ε cos t = 0` and `w' = u - w` at every real `t`.
Both profiles are differentiable and `u` has a differentiable first derivative. The pair is
unique among coefficient pairs in that ball satisfying `originalEquations`; no uniqueness
of functions is claimed. -/
theorem exists_periodic_solution (ε : ℝ) (he : |ε| ≤ 1/512) :
    ∃ v ∈ closedBall (0 : V) (1/32), originalEquations ε v ∧
      (∀ b ∈ closedBall (0 : V) (1/32), originalEquations ε b → b = v) ∧
      (∀ j (t : ℝ), HasSum (fun n : ℤ => coeff (v j) n * Complex.exp (n * t * Complex.I))
        ((profile v j t : ℝ) : ℂ)) ∧
      (∀ j, Function.Periodic (profile v j) (2 * Real.pi)) ∧
      (∀ j, Differentiable ℝ (profile v j)) ∧
      Differentiable ℝ (deriv (profile v 0)) ∧
      ∀ t : ℝ,
        deriv (deriv (profile v 0)) t - deriv (profile v 0) t +
          profile v 0 t * (profile v 0 t - 1/2) * (1 - profile v 0 t) -
          profile v 1 t + ε * Real.cos t = 0 ∧
        deriv (profile v 1) t = profile v 0 t - profile v 1 t := by
  obtain ⟨v, hv, hz, hu, -, -, hsum, hp, hd, hd₂, hE⟩ :=
    fhn.exists_real_solution fhn_checks fhn_chunkChecks ε (epsBar_le he)
  rw [xBar_eq, r₀_eq] at hv hu
  refine ⟨v, hv, (originalEquations_iff ε v).2 ((rawF_eq ε v).symm.trans hz),
    fun b hb hbz => hu b hb ((rawF_eq ε b).trans ((originalEquations_iff ε b).1 hbz)),
    hsum, hp, hd, hd₂ 0 rfl, fun t => ⟨?_, ?_⟩⟩
  · have e := hE 0 t
    rw [real_forcing_zero] at e
    simp [Fin.sum_univ_two, fhn, SystemFourierLeafQ.evalBanach_f, rate, CompPoly.evalBanach] at e
    simp only [profile]
    linear_combination e
  · have e := hE 1 t
    rw [real_forcing_one] at e
    simp [Fin.sum_univ_two, fhn, SystemFourierLeafQ.evalBanach_f, rate, CompPoly.evalBanach] at e
    simp only [profile]
    linear_combination e

end FourierFitzHughNagumo
