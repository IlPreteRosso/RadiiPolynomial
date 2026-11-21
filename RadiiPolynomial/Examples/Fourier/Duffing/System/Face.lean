import RadiiPolynomial.Examples.Fourier.Duffing.System.Certificate

/-!
# Book §10.1 Helmholtz–Duffing as a first-order system: the endpoint and the comparison

The Duffing problem `u'' + u'/10 + 4u − u² = cos t` with the derivative unknown `u' = λ w`
(`λ = 11`, example data) on `X² = (ℓ²_m(ℤ; ℂ))²`, `m_n = (1 + |n|)²`, with the maximum norm. Its
coefficient equations are, for every mode `n`,
`i n u_n − λ w_n = 0` and `4 u_n + λ (i n + 1/10) w_n − (u ⋆ u)_n − g_n = 0`
(`rawFs_zero_apply`, `rawFs_one_apply`).

* **The endpoint** `existsUnique_system`: these equations have exactly one solution in the closed
  ball of radius `1/10000` about the centre `(ā, D ā/λ)`, from the system theorem
  `Fourier.PolynomialSystem.existsUnique_rawF` at the data and the four bounds of
  `System/Certificate.lean`, the first-order bound `N = 2 K r` of the polynomials `0` and
  `X 0 * X 0` (`lipschitzBoundK_fsys_sub`, `K = 10`) and the radii inequality at `Z₂ = 546`.
* **The comparison** with the one-unknown example: the first equation gives `λ w_n = i n u_n` on
  every mode, and the second becomes the one-unknown equation `μ_n u_n − (u ⋆ u)_n − g_n = 0`
  (`rawFs_eq_zero_iff`); this is coefficientwise and needs no derivative on the weighted space.
  The maximum-norm ball bounds `‖u − ā‖` by the radius, so the uniqueness of the one-unknown zero
  (`FourierDuffing.Polynomial.Face.existsUnique_raw_polyFace`) identifies the first component
  (`fst_eq_of_zero`): the system zero is `(u*, D u*/λ)` with `u*` the one-unknown zero `xPoly`
  (`xSys_fst`, `coeff_xSys_snd`).
-/

open scoped ENNReal DiscreteConvolution
open Metric
open RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier.Duffing (duffing)
open FourierDuffing.Polynomial FourierDuffing.Polynomial.Certificate
open FourierDuffing.System.Numbers (lam)
open FourierDuffing.System.Certificate
open MvPolyBridge

noncomputable section

namespace FourierDuffing.System.Face

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-! ### The coefficient equations -/

/-- The first coefficient equation: `i n u_n − λ w_n`. -/
theorem rawFs_zero_apply (a : Fin 2 → X) (n : ℤ) :
    rawFs a 0 n = Complex.I * n * coeff (a 0) n - lam * coeff (a 1) n := by
  simp only [rawFs, Fourier.PolynomialSystem.rawF, Fin.sum_univ_two]
  simp [μs, gsys, Fourier.PolynomialFace.rawEval, sub_eq_add_neg]

/-- The second coefficient equation: `4 u_n + λ (i n + 1/10) w_n − (u ⋆ u)_n − g_n`. -/
theorem rawFs_one_apply (a : Fin 2 → X) (n : ℤ) :
    rawFs a 1 n = 4 * coeff (a 0) n + lam * (Complex.I * n + 1 / 10) * coeff (a 1) n -
      (coeff (a 0) ⋆ᵣ₊ coeff (a 0)) n - coeff g n := by
  simp only [rawFs, Fourier.PolynomialSystem.rawF, Fin.sum_univ_two]
  rfl

/-- **Elimination of the derivative unknown**: the coefficient equations of the system hold exactly
when `λ w_n = i n u_n` on every mode and `u` solves the one-unknown coefficient equations
`μ_n u_n − (u ⋆ u)_n − g_n = 0`. -/
theorem rawFs_eq_zero_iff (a : Fin 2 → X) :
    rawFs a = 0 ↔
      (∀ n : ℤ, (lam : ℂ) * coeff (a 1) n = Complex.I * n * coeff (a 0) n) ∧ rawF (a 0) = 0 := by
  have key : ∀ n : ℤ, (lam : ℂ) * coeff (a 1) n = Complex.I * n * coeff (a 0) n →
      rawFs a 1 n = rawF (a 0) n := fun n e => by
    rw [rawFs_one_apply, rawF, μ, duffing]
    push_cast
    linear_combination (Complex.I * n + 1 / 10) * e +
      ((n : ℂ) ^ 2 * coeff (a 0) n) * Complex.I_sq
  constructor
  · intro h0
    have e0 : ∀ n : ℤ, (lam : ℂ) * coeff (a 1) n = Complex.I * n * coeff (a 0) n := fun n => by
      have h := congrFun (congrFun h0 0) n
      rw [rawFs_zero_apply, Pi.zero_apply, Pi.zero_apply] at h
      linear_combination -h
    refine ⟨e0, funext fun n => ?_⟩
    have h := congrFun (congrFun h0 1) n
    rw [key n (e0 n)] at h
    exact h
  · rintro ⟨e0, h1⟩
    funext l n
    revert l
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [rawFs_zero_apply, e0 n, sub_self, Pi.zero_apply, Pi.zero_apply]
    · rw [key n (e0 n), h1]
      rfl

/-! ### The endpoint -/

/-- **The first-order bound of the system**: the centred difference of the physical directional
recursion of the second polynomial `X 0 * X 0` at the radii `β + δ` and `β`, product constant
`K = 10`, is `2 K δ_u` (the first polynomial `0` contributes `0`). -/
theorem lipschitzBoundK_fsys_sub (u : ℝ) (β δ : Fin 2 → ℝ) :
    (fsys 1).lipschitzBoundK 10 u (β + δ) - (fsys 1).lipschitzBoundK 10 u β = 2 * (10 * δ 0) := by
  change (CompPoly.mul (.X 0) (.X 0) : CompPoly 2).lipschitzBoundK 10 u _ -
    (CompPoly.mul (.X 0) (.X 0) : CompPoly 2).lipschitzBoundK 10 u _ = _
  simp only [CompPoly.lipschitzBoundK, CompPoly.normBoundK, Pi.add_apply]
  ring

/-- **The radii inequality of the system** at `Z₂ = 546` and the radius `1/10000`. -/
theorem radii_system : generalRadiiPolynomial ((Polynomial.Numbers.Y0Q : ℚ) : ℝ) cert.Z₀
    ((Polynomial.Numbers.Z1Q : ℚ) : ℝ) (fun _ => ((System.Numbers.Z2sQ : ℚ) : ℝ))
    (Polynomial.Numbers.radiusQ : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ System.Numbers.check_radii

/-- **The system zero through the system face**: the coefficient equations of the first-order
system, `i n u_n − λ w_n = 0` and `4 u_n + λ (i n + 1/10) w_n − (u ⋆ u)_n − g_n = 0` for every `n`,
have exactly one solution in the closed ball of radius `1/10000` (maximum norm) about the centre
`(ā, D ā/λ)`. The proof is one application of the system theorem
`Fourier.PolynomialSystem.existsUnique_rawF` with `Y₀ = 71/10⁶`, `Z₀ = 1/1000`, `Z₁ = 9/100`,
`‖A_X‖ ≤ 27.3`, `N = 2 K r` and `Z₂ = 546` (example data). -/
theorem existsUnique_system :
    ∃! a ∈ closedBall xBar (Polynomial.Numbers.radiusQ : ℝ), rawFs a = 0 := by
  have hr : (0 : ℝ) < (Polynomial.Numbers.radiusQ : ℝ) := by norm_num [Polynomial.Numbers.radiusQ]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2⟩ := System.Numbers.checks
  have hZ2' : ((System.Numbers.AXsQ : ℚ) : ℝ) * (2 * (10 * (Polynomial.Numbers.radiusQ : ℝ))) ≤
      ((System.Numbers.Z2sQ : ℚ) : ℝ) * (Polynomial.Numbers.radiusQ : ℝ) := by
    have h : (2 * 10 * ((System.Numbers.AXsQ : ℚ) : ℝ)) ≤ ((System.Numbers.Z2sQ : ℚ) : ℝ) := by
      exact_mod_cast hZ2
    nlinarith
  refine Fourier.PolynomialSystem.existsUnique_rawF polyRowBound S μs tail_bdd Mh fsys gsys Lc
    headProj_Mh_headProj isUnit_det_μs (β := fun i => ‖xBar i‖)
    (δ := fun _ => (Polynomial.Numbers.radiusQ : ℝ)) hr norm_Gs_xBar_le norm_Ds_le
    norm_DG_sub_B_le (fun l => ?_) (fun _ => le_rfl) (fun _ => le_rfl) norm_AX_le hZ2'
    radii_system
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, (lipschitzBoundK_fsys_sub _ _ _).le⟩
  simp only [fsys, Matrix.cons_val_zero, CompPoly.lipschitzBoundK, sub_self]
  positivity

/-- **The system zero**: the unique solution of the coefficient equations of the system in the
closed ball of radius `1/10000` about `(ā, D ā/λ)`. -/
def xSys : Fin 2 → X := existsUnique_system.exists.choose

/-- The system zero lies in the ball. -/
theorem xSys_ball : xSys ∈ closedBall xBar (Polynomial.Numbers.radiusQ : ℝ) :=
  existsUnique_system.exists.choose_spec.1

/-- The system zero solves the coefficient equations. -/
theorem xSys_zero : rawFs xSys = 0 := existsUnique_system.exists.choose_spec.2

/-! ### The comparison with the one-unknown example -/

/-- **The first component of a system zero is the one-unknown zero**: a solution `(u, w)` of the
coefficient equations in the ball of radius `1/10000` about `(ā, D ā/λ)` has `u = x` for every
zero `x` of the one-unknown coefficient equations in the ball of radius `1/10000` about `ā`. The
first equation eliminates `w` coefficientwise (`rawFs_eq_zero_iff`), the maximum-norm ball bounds
`‖u − ā‖`, and the one-unknown uniqueness `existsUnique_raw_polyFace` concludes. -/
theorem fst_eq_of_zero {a : Fin 2 → X} (ha : a ∈ closedBall xBar (Polynomial.Numbers.radiusQ : ℝ))
    (h0 : rawFs a = 0) {x : X} (hx : x ∈ closedBall abar (Polynomial.Numbers.radiusQ : ℝ))
    (hx0 : rawF x = 0) : a 0 = x := by
  have ha0 : a 0 ∈ closedBall abar (Polynomial.Numbers.radiusQ : ℝ) :=
    (dist_le_pi_dist a xBar 0).trans ha
  exact Polynomial.Face.existsUnique_raw_polyFace.unique ⟨ha0, ((rawFs_eq_zero_iff a).1 h0).2⟩
    ⟨hx, hx0⟩

/-- **The comparison theorem**: the first component of the system zero is the zero `xPoly` of the
one-unknown example. -/
theorem xSys_fst : xSys 0 = xPoly := fst_eq_of_zero xSys_ball xSys_zero xPoly_ball xPoly_zero

/-- The second component of the system zero is the scaled derivative `D u*/λ` of the one-unknown
zero, coefficient by coefficient: `w_n = i n u*_n/λ` on every mode. -/
theorem coeff_xSys_snd (n : ℤ) : coeff (xSys 1) n = Complex.I * n / lam * coeff xPoly n := by
  have e := ((rawFs_eq_zero_iff xSys).1 xSys_zero).1 n
  rw [xSys_fst] at e
  field_simp
  linear_combination e

end FourierDuffing.System.Face

end
