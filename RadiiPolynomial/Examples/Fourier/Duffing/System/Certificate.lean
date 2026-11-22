import RadiiPolynomial.Applications.Fourier.PolynomialSystem
import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Face
import RadiiPolynomial.Examples.Fourier.Duffing.System.Blocks
import RadiiPolynomial.Examples.Fourier.Duffing.System.Numbers

/-!
# Book §10.1 Helmholtz–Duffing as a first-order system: the certificate

The Duffing problem `u'' + u'/10 + 4u − u² = cos t` of `Examples/Fourier/Duffing/Polynomial/`,
written with the derivative unknown `u' = λ w` (`λ = 11`, example data, `Numbers.lam`) as a system
of two unknowns `(u, w)` on the same carrier `X = ℓ²_m(ℤ; ℂ)`, `m_n = (1 + |n|)²`, with the
maximum norm on `X²`, the head `|n| ≤ 10` for both unknowns and the coefficient equations
`i n u_n − λ w_n = 0`, `4 u_n + λ (i n + 1/10) w_n − (u ⋆ u)_n − g_n = 0`.

* **The data, by formula from the stored one-unknown data.** The matrix symbol
  `μ(n) = [[i n, −λ], [4, λ (i n + 1/10)]]` (`μs`) has `det μ(n) = λ μ_n` with the one-unknown
  symbol `μ_n = −n² + i n/10 + 4` (`det_μs`), so its tail inverse is `μ_n⁻¹` times the matrix
  `[[i n + 1/10, 1], [−4/λ, i n/λ]]` (`tailSymbol_μs`). The polynomials are `0` and `X 0 * X 0`,
  the forcing is `(0, g)`, the centre is `(ā, D ā/λ)` with `D = diag_{|n| ≤ 10}(i n)` (`xBar`),
  and the system head preconditioner is built from the stored scalar approximate inverse `M`:
  `M_h = [[M (D + 1/10), M], [(D M (D + 1/10) − P)/λ, D M/λ]]` (`Mh`).
* **The tail inverse over all modes beyond the head.** `|n| ‖μ₁₁‖ ≤ 11 ‖μ_n‖` for `|n| ≥ 11`
  (with `t = n²`: `121 ‖μ_n‖² − t ‖μ₁₁‖² = (t − 121)(121 t − 16)`), so the entries of the second
  column of the tail inverse are at most `‖μ₁₁‖⁻¹` and the others at most `1`
  (`norm_tailSymbol_μs_le`).
* **The identities.** At the centre the first equation vanishes and the second is the one-unknown
  residual (`rawF_xBar_zero`, `rawF_xBar_one`); the `u` row of the preconditioned map is the
  one-unknown preconditioned map and the `w` row has the coefficients `(i n/λ) G(ā)_n`
  (`G_xBar_zero`, `coeff_G_xBar_one`). The head defect is `P − M_h K_F = [[E, 0], [D E/λ, 0]]`
  with the one-unknown defect `E = P − M K_H` (`Ds_apply`). The Jacobian of the polynomials at
  the centre is `L_c` (`jac_eq`, read off `coeff_jacX` with `∂₀ (X₀ X₀) = 2 ā`), so
  `DG − B_F = −(T L_c + M_h P L_c Q)` (`DG_sub_blockMap_of_jacX_eq`) acts on the first unknown
  only, row by row through the tail defect of the one-unknown family with the head operators `M`
  and `D M/λ` and the second column of the tail inverse (`DG_sub_B_apply`). The preconditioner `A_X` acts by
  the blocks `(M_h)_{lj} P + diag(d_{lj})` (`AX_apply`).
* **The four bounds.** `Y₀ = 71/10⁶` (the `u` row is the one-unknown bound; the `w` row is the
  check `qsum y0wTerm ≤ Y0Q²`), `Z₀ = 1/1000` (the `w` row is at most `(N/λ) ‖E‖ ≤ ‖E‖`),
  `Z₁ = 9/100` (both rows by `√(H² + (‖μ₁₁‖⁻¹ ‖β‖)²)`, the `w` row with `H` scaled by `N/λ`),
  `‖A_X‖ ≤ 27.3` (row sums of the block bounds `max(Schur, tail)`), and the radii inequality at
  `Z₂ = 546`.
-/

open RadiiPolynomial.Fourier (cosineForcing)

open scoped ENNReal DiscreteConvolution
open Metric
open RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier.Duffing
  (duffing forcing_supp duffing_ne_zero norm_tailSymbol_duffing_le sq_norm_duffing)
open FourierDuffing.Certificate (control_hN duffing_eq_toC sq_norm_duffing_control)
open FourierDuffing.Polynomial FourierDuffing.Polynomial.Certificate
open FourierDuffing.System.Numbers (lam)
open RadiiPolynomial.Certification.Fourier (toC toC_cmul sq_norm_toC sum_eq_list cast_qsum qsum idx
  mem_idx sum_headF_eq_list)
open RadiiPolynomial.Certification.Fourier.Quadratic (idx2 nodup_idx2 mem_support_iff)
open MvPolyBridge

noncomputable section

namespace FourierDuffing.System.Certificate

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-! ### The symbol and its tail inverse -/

/-- **The matrix symbol** of the first-order system:
`μ(n) = [[i n, −λ], [4, λ (i n + 1/10)]]`. -/
def μs (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * n, -(lam : ℂ); 4, lam * (Complex.I * n + 1 / 10)]

/-- `det μ(n) = λ μ_n` with the one-unknown symbol `μ_n = −n² + i n/10 + 4`. -/
theorem det_μs (n : ℤ) : (μs n).det = lam * μ n := by
  rw [μs, Matrix.det_fin_two_of]
  simp only [μ, duffing]
  push_cast
  linear_combination (lam : ℂ) * (n : ℂ) ^ 2 * Complex.I_sq

/-- `det μ(n)` is a unit off the head. -/
theorem isUnit_det_μs : ∀ k ∉ S, IsUnit (μs k).det := fun k hk => by
  rw [det_μs]
  exact isUnit_iff_ne_zero.2 (mul_ne_zero (by norm_num) (duffing_ne_zero control_hN k hk))

/-- The factor matrix of the tail inverse: `d(n) = μ_n⁻¹ [[i n + 1/10, 1], [−4/λ, i n/λ]]`. -/
def tailCoef (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * n + 1 / 10, 1; -4 / lam, Complex.I * n / lam]

/-- **The tail inverse of the system** is the one-unknown tail symbol times `tailCoef`. -/
theorem tailSymbol_μs (n : ℤ) :
    Pi.tailSymbol (S : Set ℤ) μs n = tailSymbol (S : Set ℤ) μ n • tailCoef n := by
  by_cases hn : n ∈ (S : Set ℤ)
  · rw [Pi.tailSymbol_of_mem hn, tailSymbol_of_mem hn, zero_smul]
  · have hμ : μ n ≠ 0 := duffing_ne_zero control_hN n fun h => hn (Finset.mem_coe.2 h)
    rw [Pi.tailSymbol_of_notMem hn, tailSymbol_of_notMem hn, Matrix.inv_def, det_μs,
      Ring.inverse_eq_inv', μs, Matrix.adjugate_fin_two_of, tailCoef]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply] <;> field_simp

/-- The one-unknown tail factor `ρ = ‖μ₁₁‖⁻¹`. -/
abbrev ρ : ℝ := ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖⁻¹

/-- `‖μ₁₁‖⁻¹ ≤ 1/117` (`‖μ₁₁‖² = 117² + (11/10)²`). -/
theorem ρ_le : ρ ≤ 1 / 117 := by
  have h := sq_norm_duffing_control
  have h0 : (117 : ℝ) ≤ ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖ := by
    rw [show (((10 : ℕ) : ℤ) + 1) = 11 by norm_num]
    nlinarith [norm_nonneg (duffing (1 / 10) 4 11)]
  exact (inv_anti₀ (by norm_num) h0).trans_eq (one_div 117).symm

/-- Off the head, `121 ≤ n²`. -/
theorem sq_ge_of_notMem {n : ℤ} (hn : n ∉ S) : (121 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : n ≤ -11 ∨ 11 ≤ n := by
    rw [Finset.mem_Icc] at hn
    omega
  rcases h with h | h
  · have h' : (n : ℝ) ≤ -11 := by exact_mod_cast h
    nlinarith
  · have h' : (11 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- **The monotone tail bound** of the `(1,1)` entry: `‖(i n/λ) μ_n⁻¹‖ ≤ ‖μ₁₁‖⁻¹` on every mode
off the head (`121 ‖μ_n‖² − n² ‖μ₁₁‖² = (n² − 121)(121 n² − 16) ≥ 0`). -/
theorem norm_ik_tailSymbol_le (n : ℤ) :
    ‖Complex.I * n / lam * tailSymbol (S : Set ℤ) μ n‖ ≤ ρ := by
  by_cases hn : n ∈ (S : Set ℤ)
  · rw [tailSymbol_of_mem hn, mul_zero, norm_zero]
    positivity
  · have hnS : n ∉ S := fun h => hn (Finset.mem_coe.2 h)
    have hμ : μ n ≠ 0 := duffing_ne_zero control_hN n hnS
    have hμ0 : 0 < ‖μ n‖ := norm_pos_iff.2 hμ
    have h11 : 0 < ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖ :=
      norm_pos_iff.2 (duffing_ne_zero control_hN _ (by decide))
    have ht := sq_ge_of_notMem hnS
    have key : |(n : ℝ)| * ‖duffing (1 / 10) 4 (((10 : ℕ) : ℤ) + 1)‖ ≤ 11 * ‖μ n‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, sq_abs, show (((10 : ℕ) : ℤ) + 1) = 11 by norm_num,
        sq_norm_duffing_control, μ, sq_norm_duffing]
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0 : ℝ) ≤ 121 * (n : ℝ) ^ 2 - 16)]
    rw [tailSymbol_of_notMem hn, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, norm_inv, Complex.norm_natCast, ρ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), ← div_eq_mul_inv,
      div_le_iff₀ hμ0]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h11]
    push_cast
    linarith

/-- The `(0,1)` entry is the one-unknown tail symbol: `‖μ_n⁻¹‖ ≤ ‖μ₁₁‖⁻¹`. -/
theorem norm_tailSymbol_le (n : ℤ) : ‖tailSymbol (S : Set ℤ) μ n‖ ≤ ρ :=
  norm_tailSymbol_duffing_le control_hN n

/-- The `(0,0)` entry of the tail inverse: `(i n + 1/10) μ_n⁻¹` off the head. -/
theorem tailSymbol_μs_00 (n : ℤ) : Pi.tailSymbol (S : Set ℤ) μs n 0 0 =
    tailSymbol (S : Set ℤ) μ n * (Complex.I * n + 1 / 10) := by
  rw [tailSymbol_μs]; rfl

/-- The `(0,1)` entry of the tail inverse is the one-unknown tail symbol `μ_n⁻¹`. -/
theorem tailSymbol_μs_01 (n : ℤ) :
    Pi.tailSymbol (S : Set ℤ) μs n 0 1 = tailSymbol (S : Set ℤ) μ n := by
  rw [tailSymbol_μs, Matrix.smul_apply, smul_eq_mul]
  exact mul_one _

/-- The `(1,0)` entry of the tail inverse: `−4 μ_n⁻¹/λ` off the head. -/
theorem tailSymbol_μs_10 (n : ℤ) :
    Pi.tailSymbol (S : Set ℤ) μs n 1 0 = tailSymbol (S : Set ℤ) μ n * (-4 / lam) := by
  rw [tailSymbol_μs]; rfl

/-- The `(1,1)` entry of the tail inverse: `i n μ_n⁻¹/λ` off the head. -/
theorem tailSymbol_μs_11 (n : ℤ) : Pi.tailSymbol (S : Set ℤ) μs n 1 1 =
    Complex.I * n / lam * tailSymbol (S : Set ℤ) μ n := by
  rw [tailSymbol_μs, Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- The entry bounds of the tail inverse: `ρ` in the second column, `1` in the first. -/
def tailBound : Fin 2 → Fin 2 → ℝ := ![![1, ρ], ![1, ρ]]

/-- **The tail inverse over all modes beyond the head**: every entry of `d(n)` is at most its
`tailBound`. -/
theorem norm_tailSymbol_μs_le (n : ℤ) :
    ∀ i j, ‖Pi.tailSymbol (S : Set ℤ) μs n i j‖ ≤ tailBound i j := by
  have h1 := norm_ik_tailSymbol_le n
  have h2 := norm_tailSymbol_le n
  have hρ := ρ_le
  have h0 := norm_nonneg (tailSymbol (S : Set ℤ) μ n)
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [tailSymbol_μs_00, show tailBound 0 0 = 1 from rfl]
    have e : tailSymbol (S : Set ℤ) μ n * (Complex.I * n + 1 / 10) =
        11 * (Complex.I * n / lam * tailSymbol (S : Set ℤ) μ n) +
          1 / 10 * tailSymbol (S : Set ℤ) μ n := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (11 : ℂ), norm_mul (1 / 10 : ℂ), show ‖(11 : ℂ)‖ = 11 by norm_num,
      show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]
    nlinarith
  · rw [tailSymbol_μs_01]
    exact h2
  · rw [tailSymbol_μs_10, show tailBound 1 0 = 1 from rfl, norm_mul,
      show ‖(-4 / lam : ℂ)‖ = 4 / 11 by norm_num]
    nlinarith
  · rw [tailSymbol_μs_11]
    exact h1

/-- The entries of the tail inverse are bounded. -/
theorem tail_bdd : ∀ i j, BddAbove (Set.range fun n => ‖Pi.tailSymbol (S : Set ℤ) μs n i j‖) :=
  fun i j => ⟨tailBound i j, by
    rintro _ ⟨n, rfl⟩
    exact norm_tailSymbol_μs_le n i j⟩

/-! ### The head matrix, the centre and the system face at these data -/

/-- The head diagonal `D = Λ_F(i n)` on `|n| ≤ 10`. -/
def Dh : X →L[ℂ] X := headDiag S fun n => Complex.I * n

/-- The head diagonal `D + 1/10 = Λ_F(i n + 1/10)`. -/
def Cd : X →L[ℂ] X := headDiag S fun n => Complex.I * n + 1 / 10

/-- **The blocks of the head matrix**, built from the stored head matrix `M`:
`[[M (D + 1/10), M], [(D M (D + 1/10) − P)/λ, D M/λ]]`. -/
def Bh : Fin 2 → Fin 2 → X →L[ℂ] X :=
  ![![cert.M ∘L Cd, cert.M],
    ![(lam : ℂ)⁻¹ • (Dh ∘L cert.M ∘L Cd - headProj S), (lam : ℂ)⁻¹ • (Dh ∘L cert.M)]]

/-- **The head matrix** `M_h` of the system: the block operator of `Bh`. -/
def Mh : (Fin 2 → X) →L[ℂ] (Fin 2 → X) := Pi.blockOp Bh

/-- The derivative of the nonlinearity at the centre: `L_c (u, w) = (0, L_β u)`, `β = 2ā`. -/
def Lc : (Fin 2 → X) →L[ℂ] (Fin 2 → X) := Pi.blockOp ![![0, 0], ![Face.centreAction, 0]]

/-- The polynomials of the system: `0` and `X 0 * X 0`. -/
abbrev fsys : Fin 2 → CompPoly 2 := ![.C 0, .X 0 * .X 0]

/-- The forcing of the system `(0, g)`. -/
def gsys : Fin 2 → X := ![0, g]

/-- The derivative component of the centre, `w̄ = D ā/λ`. -/
def wbar : X := (lam : ℂ)⁻¹ • Dh abar

/-- **The centre** `(ā, D ā/λ)` of the system. -/
def xBar : Fin 2 → X := ![abar, wbar]

/-- The coefficient equations of the system (the system face at these data). -/
abbrev rawFs : (Fin 2 → X) → Fin 2 → ℤ → ℂ := Fourier.PolynomialSystem.rawF μs fsys gsys

/-- The preconditioned map of the system. -/
abbrev Gs : (Fin 2 → X) → Fin 2 → X :=
  Fourier.PolynomialSystem.G polyRowBound S μs tail_bdd Mh fsys gsys

/-- The derivative of the preconditioned map. -/
abbrev DGs : (Fin 2 → X) → (Fin 2 → X) →L[ℝ] (Fin 2 → X) :=
  Fourier.PolynomialSystem.DG polyRowBound S μs tail_bdd Mh fsys

/-- The preconditioner `A_X = M_h P + T` of the system. -/
abbrev AXs : (Fin 2 → X) →L[ℂ] (Fin 2 → X) := Fourier.PolynomialSystem.AX S μs tail_bdd Mh

/-- The one-unknown preconditioned map at the stored data. -/
abbrev Gq : X := Fourier.Quadratic.G polyModerate_raw S μ Face.tail_summable cert.M
      (cosineForcing 1)
  cert.abar

/-- Every block of the head matrix has its range in the head. -/
theorem headProj_Bh (l j : Fin 2) (x : X) : headProj (𝕜 := ℂ) S (Bh l j x) = Bh l j x := by
  have hM : ∀ y, headProj (𝕜 := ℂ) S (cert.M y) = cert.M y := fun y =>
    DFunLike.congr_fun cert.hPM y
  have hD : ∀ y, headProj (𝕜 := ℂ) S (Dh y) = Dh y := fun y =>
    DFunLike.congr_fun (headProj_comp_headDiag S _) y
  have hP : ∀ y : X, headProj (𝕜 := ℂ) S (headProj (𝕜 := ℂ) S y) = headProj S y := fun y =>
    DFunLike.congr_fun (headProj_comp_headProj S) y
  revert l j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    simp [Bh, hM, hD, hP]

/-- **The head matrix maps the head into itself**: `P M_h P = M_h P`. -/
theorem headProj_Mh_headProj : Pi.headProj S ∘L Mh ∘L Pi.headProj S = Mh ∘L Pi.headProj S :=
  ContinuousLinearMap.ext fun v => funext fun l => by
    simp only [ContinuousLinearMap.comp_apply, Pi.headProj_apply, Mh, Pi.blockOp_apply, map_sum,
      headProj_Bh]

/-- `D` in coordinates: `coeff (D x) n = 1_{|n| ≤ 10} i n x_n`. -/
theorem coeff_Dh (x : X) (n : ℤ) :
    coeff (Dh x) n = if n ∈ S then Complex.I * n * coeff x n else 0 :=
  coeff_headDiag S _ x n

/-- The coefficients of the centre's derivative component: `w̄_n = i n ā_n/λ` on every mode. -/
theorem coeff_wbar (n : ℤ) : coeff wbar n = Complex.I * n / lam * coeff abar n := by
  rw [wbar, coeff_smul, Pi.smul_apply, coeff_Dh, smul_eq_mul]
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn]
    ring
  · rw [ite_eq_right hn, abar_supp n hn]
    ring

/-! ### The identities at the centre and the `Y₀` bound -/

/-- **The first coefficient equation vanishes at the centre**: `i n ā_n − λ w̄_n = 0`. -/
theorem rawF_xBar_zero (n : ℤ) : Fourier.PolynomialSystem.rawF μs fsys gsys xBar 0 n = 0 := by
  simp [Fourier.PolynomialSystem.rawF, Fin.sum_univ_two, μs, gsys, xBar, coeff_wbar,
    Fourier.PolynomialFace.rawEval]
  field_simp
  ring

/-- **The second coefficient equation at the centre is the one-unknown residual**
`μ_n ā_n − (ā ⋆ ā)_n − g_n`. -/
theorem rawF_xBar_one (n : ℤ) :
    Fourier.PolynomialSystem.rawF μs fsys gsys xBar 1 n = rawF abar n := by
  simp [Fourier.PolynomialSystem.rawF, Fin.sum_univ_two, μs, gsys, xBar, coeff_wbar,
    Fourier.PolynomialFace.rawEval, rawF, μ, duffing]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The coefficients of the preconditioned map at the centre: the head part of the residual goes
through the second column of the head matrix and of the tail inverse. -/
theorem coeff_Gs_xBar (l : Fin 2) (n : ℤ) :
    coeff (Gs xBar l) n = coeff (Bh l 1 (head (rawF abar))) n +
      Pi.tailSymbol (S : Set ℤ) μs n l 1 * rawF abar n := by
  have hJ : (fun i => ∑ k ∈ S, single k (rawFs xBar i k)) = ![0, head (rawF abar)] := by
    funext i
    refine ext_coeff (funext fun k => ?_)
    rw [coeff_sum_single]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [rawF_xBar_zero]
    · simp [coeff_head, rawF_xBar_one]
  rw [Fourier.PolynomialSystem.coeff_G polyRowBound S μs tail_bdd Mh fsys gsys isUnit_det_μs, hJ]
  simp [Mh, Fin.sum_univ_two, rawF_xBar_zero, rawF_xBar_one]

/-- The one-unknown residual through the head realization and the tail symbol. -/
theorem coeff_Gq (n : ℤ) :
    coeff Gq n =
      coeff (cert.M (head (rawF abar))) n + tailSymbol (S : Set ℤ) μ n * rawF abar n := by
  have hr : Fourier.Quadratic.rawF μ (cosineForcing 1) cert.abar = rawF abar := by
    have hc : cert.abar = abar := abar_eq.symm
    rw [hc, ← g_eq_forcing]
    rfl
  have hh : Fourier.headOfRaw S (rawF abar) = head (rawF abar) :=
    ext_coeff (funext fun k => by rw [Fourier.coeff_headOfRaw, coeff_head])
  rw [Gq, Fourier.Quadratic.coeff_G polyModerate_raw S μ Face.tail_summable cert.M (cosineForcing 1)
    (forcing_supp (by norm_num)) (duffing_ne_zero control_hN) cert.abar, Fourier.rawA, hr, hh]

/-- **The `u` row at the centre is the one-unknown preconditioned map.** -/
theorem G_xBar_zero : Gs xBar 0 = Gq :=
  ext_coeff (funext fun n => by
    rw [coeff_Gs_xBar, coeff_Gq, tailSymbol_μs_01]
    rfl)

/-- **The `w` row at the centre** has the coefficients `(i n/λ) G(ā)_n`. -/
theorem coeff_G_xBar_one (n : ℤ) :
    coeff (Gs xBar 1) n = Complex.I * n / lam * coeff Gq n := by
  rw [coeff_Gs_xBar, coeff_Gq, tailSymbol_μs_11]
  have hB : Bh 1 1 = (lam : ℂ)⁻¹ • (Dh ∘L cert.M) := rfl
  rw [hB, smul_apply, coeff_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, coeff_Dh,
    smul_eq_mul]
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn, tailSymbol_of_mem (Finset.mem_coe.2 hn)]
    ring
  · rw [ite_eq_right hn, Bilateral.coeff_eq_zero_of_headProj_comp S cert.M cert.hPM _ hn]
    ring

/-- **The `w` row at the centre, exact**: `‖G(x̄)_w‖² = ∑_{|n| ≤ 20} (n²/λ²) y0Term n`. -/
theorem norm_sq_Gs_xBar_one :
    ‖Gs xBar 1‖ ^ 2 = ((qsum (idx2 10) System.Numbers.y0wTerm : ℚ) : ℝ) := by
  have hz : ∀ n ∉ S ∪ S.image₂ (· + ·) S, coeff (Gs xBar 1) n = 0 := fun n hn => by
    rw [coeff_G_xBar_one, Fourier.Quadratic.coeff_G_abar_eq_zero polyModerate_raw S μ
      Face.tail_summable cert.M (cosineForcing 1) cert.hPM cert.abar_supp hn, mul_zero]
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := S ∪ S.image₂ (· + ·) S) fun n hn => by
      rw [norm_apply_eq, hz n hn, norm_zero, zero_mul, sq, zero_mul],
    sum_eq_list (nodup_idx2 10) (mem_support_iff 10), cast_qsum]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  have hGQ : coeff Gq n = toC (Polynomial.Numbers.polyLeaf.GQ n) :=
    Polynomial.Numbers.polyLeaf.coeff_G_abar_eq polyModerate_raw duffing_eq_toC
      (fun n => by rw [← g_eq_forcing, coeff_g]) (forcing_supp (by norm_num))
      (duffing_ne_zero control_hN) Face.tail_summable n
  have hI : ‖Complex.I * n / (lam : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 / 11 ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_natCast,
      div_pow, sq_abs]
    norm_num
  rw [norm_apply_eq, WeightedScalar.fiberTrivialization_weight, coeff_G_xBar_one, hGQ, mul_pow,
    norm_mul, mul_pow, hI, sq_norm_toC, weight_cast]
  simp only [System.Numbers.y0wTerm,
    RadiiPolynomial.Certification.Fourier.Quadratic.QuadFourierLeafQ.y0Term]
  push_cast
  ring

/-- **The `Y₀` bound of the system** `‖G(x̄)‖ ≤ 71/10⁶`: the `u` row is the one-unknown bound,
the `w` row the check `qsum y0wTerm ≤ Y0Q²`. -/
theorem norm_Gs_xBar_le : ‖Gs xBar‖ ≤ ((Polynomial.Numbers.Y0Q : ℚ) : ℝ) := by
  have hY0 : (0 : ℝ) ≤ ((Polynomial.Numbers.Y0Q : ℚ) : ℝ) := by
    norm_num [Polynomial.Numbers.Y0Q]
  refine (pi_norm_le_iff_of_nonneg hY0).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [G_xBar_zero]
    exact bounds.1
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) hY0 two_ne_zero).1 ?_
    rw [norm_sq_Gs_xBar_one]
    exact_mod_cast System.Numbers.chunk_checks.2.2.2.2

/-! ### The head defect and the `Z₀` bound -/

/-- The one-unknown head defect `E = P − M K_H`, `K_H = Λ_F(μ) − P L_β P`. -/
abbrev Eu : X →L[ℂ] X := headProj S - cert.M ∘L headBlock S μ Face.centreAction

/-- The head defect `P − M_h K_F` of the system. -/
abbrev Ds : (Fin 2 → X) →L[ℂ] (Fin 2 → X) := Pi.headProj S - Mh ∘L Pi.headBlock S μs Lc

/-- `L_c (u, w) = (0, L_β u)`. -/
theorem Lc_apply (w : Fin 2 → X) : Lc w = ![0, Face.centreAction (w 0)] := by
  funext l
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Lc, Fin.sum_univ_two]

/-- **The symbol of the system against `D`, `D + 1/10` and `μ`**: `(D + 1/10) D + 4 P = Λ_F(μ)`,
since `(i n + 1/10) i n + 4 = μ_n`. -/
theorem Cd_Dh_add (x : X) : Cd (Dh x) + (4 : ℂ) • headProj (𝕜 := ℂ) S x = headDiag S μ x :=
  ext_coeff (funext fun n => by
    simp only [Cd, coeff_add, coeff_smul, Pi.add_apply, Pi.smul_apply, coeff_headDiag, Dh,
      coeff_headProj, smul_eq_mul]
    by_cases hn : n ∈ S
    · simp only [hn, ite_true, μ, duffing]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [hn, ite_false, mul_zero, add_zero])

/-- The head block of the system on a pair: `K_F (u, w) = (D u − λ P w, 4 P u + λ (D + 1/10) w −
P L_β P u)`. -/
theorem headBlock_apply (v : Fin 2 → X) :
    Pi.headBlock S μs Lc v = ![Dh (v 0) - (lam : ℂ) • headProj (𝕜 := ℂ) S (v 1),
      (4 : ℂ) • headProj (𝕜 := ℂ) S (v 0) + (lam : ℂ) • Cd (v 1) -
        headProj (𝕜 := ℂ) S (Face.centreAction (headProj (𝕜 := ℂ) S (v 0)))] := by
  have h01 : headDiag (E := E) (p := 2) S (fun n => μs n 0 1) = -(lam : ℂ) • headProj S :=
    headDiag_const S _
  have h10 : headDiag (E := E) (p := 2) S (fun n => μs n 1 0) = (4 : ℂ) • headProj S :=
    headDiag_const S _
  have h11 : headDiag (E := E) (p := 2) S (fun n => μs n 1 1) = (lam : ℂ) • Cd :=
    headDiag_const_mul S _ _
  have h00 : headDiag (E := E) (p := 2) S (fun n => μs n 0 0) = Dh := rfl
  have hΛ : ∀ j, Pi.headDiag S μs v j = ∑ k, headDiag S (fun n => μs n j k) (v k) :=
    fun j => Pi.diagCLM_apply _ _ _ _
  funext l
  rw [Pi.headBlock, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Lc_apply, Pi.sub_apply, hΛ, Fin.sum_univ_two, Pi.headProj_apply]
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [h00, h01]
    simp [sub_eq_add_neg]
  · rw [h10, h11]
    simp [Pi.headProj_apply]

/-- The block `(D + 1/10)` of the first row against the head block reassembles `K_H`. -/
theorem Cd_headBlock (v : Fin 2 → X) :
    Cd (Pi.headBlock S μs Lc v 0) + Pi.headBlock S μs Lc v 1 =
      headBlock S μ Face.centreAction (v 0) := by
  have hCP : Cd (headProj (𝕜 := ℂ) S (v 1)) = Cd (v 1) :=
    DFunLike.congr_fun (headDiag_comp_headProj S _) (v 1)
  rw [headBlock_apply, headBlock, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← Cd_Dh_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_smul, hCP]
  abel

/-- **The head defect of the system** is `[[E, 0], [D E/λ, 0]]`: `(P − M_h K_F)(u, w) =
(E u, D E u/λ)`. -/
theorem Ds_apply (v : Fin 2 → X) :
    Ds v = ![Eu (v 0), (lam : ℂ)⁻¹ • Dh (Eu (v 0))] := by
  have hDP : Dh (headProj (𝕜 := ℂ) S (v 0)) = Dh (v 0) :=
    DFunLike.congr_fun (headDiag_comp_headProj S _) (v 0)
  have hPD : headProj (𝕜 := ℂ) S (Dh (v 0)) = Dh (v 0) :=
    DFunLike.congr_fun (headProj_comp_headDiag S _) (v 0)
  have hPP : headProj (𝕜 := ℂ) S (headProj (𝕜 := ℂ) S (v 1)) = headProj S (v 1) :=
    DFunLike.congr_fun (headProj_comp_headProj S) (v 1)
  have hsum := Cd_headBlock v
  have hK0 := congrFun (headBlock_apply v) 0
  simp only [Matrix.cons_val_zero] at hK0
  funext l
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Ds, sub_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.headProj_apply,
      Mh, Pi.blockOp_apply, Fin.sum_univ_two, Matrix.cons_val_zero]
    change headProj S (v 0) - (cert.M (Cd (Pi.headBlock S μs Lc v 0)) +
      cert.M (Pi.headBlock S μs Lc v 1)) = _
    rw [← map_add, hsum]
  · simp only [Ds, sub_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply, Pi.headProj_apply,
      Mh, Pi.blockOp_apply, Fin.sum_univ_two, Matrix.cons_val_one]
    change headProj S (v 1) - ((lam : ℂ)⁻¹ • (Dh (cert.M (Cd (Pi.headBlock S μs Lc v 0))) -
      headProj S (Pi.headBlock S μs Lc v 0)) +
        (lam : ℂ)⁻¹ • Dh (cert.M (Pi.headBlock S μs Lc v 1))) = _
    rw [← smul_add, sub_add_eq_add_sub, ← map_add, ← map_add, hsum, hK0, map_sub, map_smul, hPD,
      hPP]
    simp only [Matrix.cons_val_zero, map_sub, hDP]
    module

/-- `‖D‖ ≤ N = 10` on the head `|n| ≤ 10`. -/
theorem norm_Dh_le : ‖Dh‖ ≤ 10 :=
  norm_headDiag_le S _ (fun n hn => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have := Finset.mem_Icc.1 hn
    have h1 : (-10 : ℤ) ≤ n := by omega
    have h2 : n ≤ (10 : ℤ) := by omega
    have h1' : (-10 : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 10 := by exact_mod_cast h2
    exact abs_le.2 ⟨h1', h2'⟩) (by norm_num)

/-- **The `Z₀` bound of the system** `‖P − M_h K_F‖ ≤ Z₀` at the one-unknown `Z₀ = 1/1000`: the
`u` row is `E`, the `w` row is `D E/λ` with `‖D‖ ≤ N = 10 < λ`. -/
theorem norm_Ds_le : ‖Ds‖ ≤ cert.Z₀ := by
  have hE := cert.hZ₀
  have hZ0 : 0 ≤ cert.Z₀ := (norm_nonneg _).trans hE
  have hD : ‖Dh‖ ≤ 10 := norm_Dh_le
  refine Pi.opNorm_le_of_apply_eq_sum Ds ![![Eu, 0], ![(lam : ℂ)⁻¹ • (Dh ∘L Eu), 0]] (fun v l => ?_)
    hZ0 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Ds_apply]
    revert l
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Fin.sum_univ_two]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, add_zero]
    exact hE
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, add_zero]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (by positivity)).trans ?_
    have := mul_le_mul hD hE (norm_nonneg _) (by norm_num)
    push_cast
    nlinarith

/-! ### The derivative at the centre and the `Z₁` bound -/

/-- The symbol action of the derivative at the centre is that of `β = 2ā` of the stored
certificate. -/
theorem centreAction_eq : Face.centreAction = LB := by
  have h : ∀ (a : X) (ha : ∀ n ∉ S, coeff a n = 0), a = abar →
      Bilateral.betaOf S a ha = Bilateral.betaOf S abar abar_supp := by
    rintro a ha rfl
    rfl
  rw [Face.centreAction, h cert.abar cert.abar_supp abar_eq.symm]
  rfl

/-- Convolution with the point mass `e δ₀` on the left multiplies by `e`
(`addDelta e` is `Pi.single 0 e` by definition). -/
private theorem single_zero_conv (e : ℂ) (f : ℤ → ℂ) (n : ℤ) : (Pi.single 0 e ⋆ᵣ₊ f) n = e * f n :=
  RadiiPolynomial.DiscreteConvolution.addDelta_addRingConvolution' e f n

/-- Convolution with the point mass `e δ₀` on the right multiplies by `e`. -/
private theorem conv_single_zero (f : ℤ → ℂ) (e : ℂ) (n : ℤ) : (f ⋆ᵣ₊ Pi.single 0 e) n = f n * e :=
  RadiiPolynomial.DiscreteConvolution.addRingConvolution_addDelta' f e n

/-- The partial derivatives of the first polynomial `0` vanish: `rawEval (∂_k 0) = 0 δ₀`. -/
theorem rawEval_pderiv_fsys_zero (k : Fin 2) (c : Fin 2 → ℤ → ℂ) :
    Fourier.PolynomialFace.rawEval ((fsys 0).pderiv k) c = Pi.single 0 0 := by
  change (Pi.single 0 (algebraMap ℝ ℂ ((0 : ℚ) : ℝ)) : ℤ → ℂ) = _
  simp

/-- The first partial derivative of `X 0 * X 0` at the centre: `rawEval (∂₀ (X₀ X₀)) = 2 ā`. -/
theorem rawEval_pderiv_fsys_one_zero :
    Fourier.PolynomialFace.rawEval ((fsys 1).pderiv 0) (fun i => coeff (xBar i)) =
      coeff ((2 : ℂ) • abar) := by
  funext n
  change (Pi.single 0 (algebraMap ℝ ℂ ((1 : ℚ) : ℝ)) ⋆ᵣ₊ coeff abar) n +
    (coeff abar ⋆ᵣ₊ Pi.single 0 (algebraMap ℝ ℂ ((1 : ℚ) : ℝ))) n = _
  rw [single_zero_conv, conv_single_zero, coeff_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Rat.cast_one, map_one]
  ring

/-- The second partial derivative of `X 0 * X 0` vanishes: `rawEval (∂₁ (X₀ X₀)) = 0 δ₀`. -/
theorem rawEval_pderiv_fsys_one_one :
    Fourier.PolynomialFace.rawEval ((fsys 1).pderiv 1) (fun i => coeff (xBar i)) =
      Pi.single 0 0 := by
  funext n
  change (Pi.single 0 (algebraMap ℝ ℂ ((0 : ℚ) : ℝ)) ⋆ᵣ₊ coeff abar) n +
    (coeff abar ⋆ᵣ₊ Pi.single 0 (algebraMap ℝ ℂ ((0 : ℚ) : ℝ))) n = _
  rw [single_zero_conv, conv_single_zero]
  simp

/-- **The Jacobian of the system at the centre is `L_c`**: `J(x̄) (u, w) = (0, L_β u)`, read off
the coefficients `∑ k, rawEval (∂_k f_l)(x̄) ⋆ v_k` (`coeff_jacX`) with `∂₀ (X₀ X₀) = 2 ā`. -/
theorem jac_eq : Fourier.PolynomialFace.jacX polyRowBound fsys xBar = Lc.restrictScalars ℝ := by
  refine ContinuousLinearMap.ext fun v => funext fun l => ext_coeff (funext fun n => ?_)
  change coeff (Fourier.PolynomialFace.jacX polyRowBound fsys xBar v l) n = coeff (Lc v l) n
  rw [Fourier.PolynomialFace.coeff_jacX, Finset.sum_apply, Fin.sum_univ_two, Lc_apply]
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [rawEval_pderiv_fsys_zero, rawEval_pderiv_fsys_zero, single_zero_conv, single_zero_conv]
    simp
  · rw [rawEval_pderiv_fsys_one_zero, rawEval_pderiv_fsys_one_one, single_zero_conv, zero_mul,
      add_zero, ← coeff_convCLM polyRowBound, map_smul, smul_apply,
      two_polyProd, ← centreAction_eq]
    rfl

/-- The tail inverse in coordinates of the product. -/
theorem tailDiag_apply (w : Fin 2 → X) (l : Fin 2) :
    Pi.tailDiag (S : Set ℤ) μs tail_bdd w l =
      ∑ j, diagCLM (fun n => Pi.tailSymbol (S : Set ℤ) μs n l j) (tail_bdd l j) (w j) :=
  Pi.diagCLM_apply _ _ _ _

/-- The row `l` of `DG(x̄) − B_F`: the tail defect of the one-unknown family with the head operator
`(M_h)_{l1}` and the tail diagonal `d(n)_{l1}`. -/
abbrev TD (l : Fin 2) : X →L[ℂ] X :=
  tailDefect (Moderate.weightedScalar_iff.mpr polyModerate_raw)
    (Bilateral.betaOf S cert.abar cert.abar_supp) S (Bh l 1)
    (fun n => Pi.tailSymbol (S : Set ℤ) μs n l 1) (tail_bdd l 1)

/-- **The defect identity of the system** `DG(x̄) − B_F = −(T L_c + M_h P L_c Q)` (the exact
Jacobian `jac_eq` in `DG_sub_blockMap_of_jacX_eq`): it acts on the first unknown only, row `l` by
`−TD l`. -/
theorem DG_sub_B_apply (v : Fin 2 → X) (l : Fin 2) :
    (DGs xBar - (Pi.blockMap S μs Lc Mh).restrictScalars ℝ) v l = -(TD l (v 0)) := by
  rw [Fourier.PolynomialSystem.DG_sub_blockMap_of_jacX_eq polyRowBound S μs tail_bdd Mh fsys xBar
    Lc jac_eq]
  change -(Pi.tailDiag (S : Set ℤ) μs tail_bdd (Lc v) +
    Mh (Pi.headProj (𝕜 := ℂ) S (Lc (Pi.tailProj (𝕜 := ℂ) S v)))) l = _
  simp only [Pi.add_apply, tailDiag_apply, Mh, Pi.blockOp_apply, Fin.sum_univ_two,
    Pi.headProj_apply, Pi.tailProj_apply, Lc_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, zero_add, TD, tailDefect_apply]
  abel

/-- **The `Z₁` bound of the system** `‖DG(x̄) − B_F‖ ≤ 9/100`: both rows are tail defects bounded
by `√(H² + (‖μ₁₁‖⁻¹ ‖β‖)²)`, the `w` row with the head operator `D M/λ` (`‖D‖ ≤ N = 10 < λ`) and
the tail entries `i n/(λ μ_n)` (`norm_ik_tailSymbol_le`). -/
theorem norm_DG_sub_B_le :
    ‖DGs xBar - (Pi.blockMap S μs Lc Mh).restrictScalars ℝ‖ ≤
      ((Polynomial.Numbers.Z1Q : ℚ) : ℝ) := by
  have hH := cert.hH
  have hH0 : 0 ≤ cert.H := (norm_nonneg _).trans hH
  have hD : ‖Dh‖ ≤ 10 := norm_Dh_le
  have hsq : √(cert.H ^ 2 + (ρ * 1 * ‖Bilateral.betaOf S cert.abar cert.abar_supp‖) ^ 2) ≤
      ((Polynomial.Numbers.Z1Q : ℚ) : ℝ) := by
    rw [mul_one, ρ, inv_mul_eq_div]
    exact (Real.sqrt_le_sqrt Z1_ok).trans_eq (Real.sqrt_sq bounds.2.2.2.1)
  have hrow : ∀ l, ‖TD l‖ ≤ ((Polynomial.Numbers.Z1Q : ℚ) : ℝ) := by
    have hTl : ∀ l, ‖diagCLM (E := E) (p := 2) (fun n => Pi.tailSymbol (S : Set ℤ) μs n l 1)
        (tail_bdd l 1) ∘L Face.centreAction‖ ≤
          ρ * 1 * ‖Bilateral.betaOf S cert.abar cert.abar_supp‖ := fun l =>
      norm_tail_term_le_of_bound _ _ _ _ (fun k => (norm_tailSymbol_μs_le k l 1).trans
        (by revert l; exact Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩)) (by positivity)
    have hPB : ∀ l, headProj (𝕜 := ℂ) S ∘L Bh l 1 = Bh l 1 := fun l =>
      ContinuousLinearMap.ext fun x => headProj_Bh l 1 x
    have hrS : ∀ l, ∀ k ∈ S, Pi.tailSymbol (S : Set ℤ) μs k l 1 = 0 := fun l k hk => by
      rw [Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk), Matrix.zero_apply]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (norm_tailDefect_le _ _ S _ _ _ (hPB 0) (hrS 0) hH (hTl 0)).trans hsq
    · refine (norm_tailDefect_le (Moderate.weightedScalar_iff.mpr polyModerate_raw)
        (Bilateral.betaOf S cert.abar cert.abar_supp) S (Bh 1 1) _ (tail_bdd 1 1) (hPB 1) (hrS 1)
        (H := cert.H) ?_ (hTl 1)).trans hsq
      have e : Bh 1 1 ∘L headProj (𝕜 := ℂ) S ∘L Face.centreAction ∘L tailProj (𝕜 := ℂ) S =
          (lam : ℂ)⁻¹ • (Dh ∘L (cert.M ∘L headProj (𝕜 := ℂ) S ∘L Face.centreAction ∘L
            tailProj (𝕜 := ℂ) S)) := by
        rw [show Bh 1 1 = (lam : ℂ)⁻¹ • (Dh ∘L cert.M) from rfl, ContinuousLinearMap.smul_comp]
        rfl
      rw [e]
      refine (norm_smul_le ((lam : ℂ)⁻¹) (Dh ∘L (cert.M ∘L headProj (𝕜 := ℂ) S ∘L
        Face.centreAction ∘L tailProj (𝕜 := ℂ) S))).trans ?_
      rw [norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (by positivity)).trans ?_
      have := mul_le_mul hD hH (norm_nonneg _) (by norm_num)
      push_cast
      nlinarith
  refine Pi.opNorm_le_of_apply_eq_sum _ (fun l => ![-(TD l).restrictScalars ℝ, 0])
    (fun v l => ?_) ((norm_nonneg _).trans (hrow 0)) (fun l => ?_)
  · rw [DG_sub_B_apply, Fin.sum_univ_two]
    simp
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg,
      ContinuousLinearMap.norm_restrictScalars, norm_zero, add_zero]
    exact hrow l

/-! ### The preconditioner and its norm -/

/-- The block `(l, j)` of the preconditioner: `(M_h)_{lj} P + diag(d_{lj})`. -/
abbrev AXblock (l j : Fin 2) : X →L[ℂ] X :=
  Bh l j ∘L headProj S + diagCLM (fun n => Pi.tailSymbol (S : Set ℤ) μs n l j) (tail_bdd l j)

/-- **The blocks of the preconditioner**: `(A_X v)_l = ∑_j ((M_h)_{lj} P + diag(d_{lj})) v_j`. -/
theorem AX_apply (v : Fin 2 → X) (l : Fin 2) : AXs v l = ∑ j, AXblock l j (v j) := by
  change (Fourier.PolynomialSystem.AX S μs tail_bdd Mh v) l = _
  rw [Fourier.PolynomialSystem.AX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply, Mh, Pi.blockOp_apply,
    Pi.headProj_apply, tailDiag_apply, AXblock, Fin.sum_univ_two]
  abel

/-- **The Schur bound of a head block from its rational mirror**: an operator with
`P T P = T` whose matrix on the head is `toC ∘ b` has `‖T‖ ≤ A` once the normalized row and
column sums of `b` are at most `R` and `C` and `R C ≤ A²`. -/
theorem norm_le_of_schurQ (T : X →L[ℂ] X) (b : ℤ → ℤ → ℚ × ℚ)
    (hT : headProj (𝕜 := ℂ) S ∘L T ∘L headProj (𝕜 := ℂ) S = T)
    (hb : ∀ i ∈ S, ∀ j ∈ S, matrixOf T i j = toC (b i j)) {R C A : ℚ}
    (hR : ∀ i ∈ idx 10, System.Numbers.schurRowQ b i ≤ R)
    (hC : ∀ j ∈ idx 10, System.Numbers.schurColQ b j ≤ C) (hRC : R * C ≤ A ^ 2) (hR0 : 0 ≤ R)
    (hC0 : 0 ≤ C) (hA0 : 0 ≤ A) : ‖T‖ ≤ A := by
  refine (norm_le_sqrt_of_block T hT (R := (R : ℝ)) (C := (C : ℝ)) (by exact_mod_cast hR0)
    (by exact_mod_cast hC0) (fun i hi => ?_) (fun j hj => ?_)).trans ?_
  · refine le_trans ?_ (show ((System.Numbers.schurRowQ b i : ℚ) : ℝ) ≤ R by
      exact_mod_cast hR i (mem_idx.2 (Finset.mem_Icc.1 hi)))
    rw [System.Numbers.schurRowQ, cast_qsum, ← sum_headF_eq_list]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [schurEntry, hb i hi j hj, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim _ i j
  · refine le_trans ?_ (show ((System.Numbers.schurColQ b j : ℚ) : ℝ) ≤ C by
      exact_mod_cast hC j (mem_idx.2 (Finset.mem_Icc.1 hj)))
    rw [System.Numbers.schurColQ, cast_qsum, ← sum_headF_eq_list]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [schurEntry, hb i hi j hj, WeightedScalar.fiberTrivialization_weight,
      WeightedScalar.fiberTrivialization_weight]
    exact weighted_le_reim _ i j
  · exact (Real.sqrt_le_sqrt (by exact_mod_cast hRC)).trans_eq
      (Real.sqrt_sq (by exact_mod_cast hA0))

/-- The matrix of the stored head matrix is its rational mirror. -/
theorem matrixOf_M (i j : ℤ) : matrixOf cert.M i j = toC (Polynomial.Numbers.polyLeaf.MQ i j) :=
  Polynomial.Numbers.polyLeaf.matrixOf_Mop (m := polyWeight) i j

/-- The matrix of `M (D + 1/10)` on the head: `M_ij (i j + 1/10)`. -/
theorem matrixOf_M_Cd (i : ℤ) {j : ℤ} (hj : j ∈ S) :
    matrixOf (cert.M ∘L Cd) i j = toC (System.Numbers.b00Q i j) := by
  have hCs : Cd (single j (1 : ℂ)) =
      (Complex.I * j + 1 / 10) • single (E := E) (p := 2) j (1 : ℂ) :=
    ext_coeff (funext fun n => by
      rw [Cd, coeff_headDiag, coeff_smul, Pi.smul_apply, coeff_single, smul_eq_mul]
      by_cases hn : n = j
      · subst hn
        simp [hj]
      · simp [hn])
  have hc : toC (FourierDuffing.Numbers.c₁Q, (j : ℚ)) = Complex.I * j + 1 / 10 := by
    apply Complex.ext <;> simp [toC, FourierDuffing.Numbers.c₁Q]
  rw [matrixOf, ContinuousLinearMap.comp_apply, hCs, map_smul, coeff_smul, Pi.smul_apply,
    smul_eq_mul, ← matrixOf, matrixOf_M, System.Numbers.b00Q, toC_cmul, hc, mul_comm]

/-- The stored head matrix reads the head only: `M P = M`. -/
theorem M_comp_headProj : cert.M ∘L headProj (𝕜 := ℂ) S = cert.M := by
  change finMatrixCLM (E := E) (p := 2) (RadiiPolynomial.Fourier.IkData.headF 10)
      (fun i j => toC (Polynomial.Numbers.polyLeaf.MQ i j)) ∘L
        headProj (RadiiPolynomial.Fourier.IkData.headF 10) =
    finMatrixCLM (RadiiPolynomial.Fourier.IkData.headF 10)
      (fun i j => toC (Polynomial.Numbers.polyLeaf.MQ i j))
  exact finMatrixCLM_comp_headProj _ _

/-- **The Schur bound of `M`**: `‖M‖ ≤ 10.96`. -/
theorem norm_M_le : ‖cert.M‖ ≤ ((System.Numbers.A01Q : ℚ) : ℝ) := by
  obtain ⟨-, hRC, -, -, hR0, hC0, -, hA, -⟩ := System.Numbers.checks
  have hM : ∀ y, headProj (𝕜 := ℂ) S (cert.M y) = cert.M y := fun y =>
    DFunLike.congr_fun cert.hPM y
  have hMP := M_comp_headProj
  refine norm_le_of_schurQ cert.M Polynomial.Numbers.polyLeaf.MQ
    (by rw [hMP]; exact cert.hPM) (fun i _ j _ => matrixOf_M i j)
    System.Numbers.chunk_checks.2.2.1 System.Numbers.chunk_checks.2.2.2.1 hRC hR0 hC0
    (by linarith)

/-- **The Schur bound of `M (D + 1/10)`**: `‖M (D + 1/10)‖ ≤ 16.34`. -/
theorem norm_M_Cd_le : ‖cert.M ∘L Cd‖ ≤ ((System.Numbers.A00Q : ℚ) : ℝ) := by
  obtain ⟨hRC, -, hR0, hC0, -, -, hA, -⟩ := System.Numbers.checks
  have hM : ∀ y, headProj (𝕜 := ℂ) S (cert.M y) = cert.M y := fun y =>
    DFunLike.congr_fun cert.hPM y
  have hCP : ∀ y, Cd (headProj (𝕜 := ℂ) S y) = Cd y := fun y =>
    DFunLike.congr_fun (headDiag_comp_headProj S _) y
  refine norm_le_of_schurQ (cert.M ∘L Cd) System.Numbers.b00Q
    (ContinuousLinearMap.ext fun x => by simp only [ContinuousLinearMap.comp_apply, hCP, hM])
    (fun i _ j hj => matrixOf_M_Cd i hj)
    System.Numbers.chunk_checks.1 System.Numbers.chunk_checks.2.1 hRC hR0 hC0 (by linarith)

/-- The head bounds of record of the four blocks of `M_h`: `A00Q`, `A01Q`, `(10 A00Q + 1)/λ`,
`10 A01Q/λ`. -/
def headBound : Fin 2 → Fin 2 → ℝ :=
  ![![((System.Numbers.A00Q : ℚ) : ℝ), ((System.Numbers.A01Q : ℚ) : ℝ)],
    ![(10 * ((System.Numbers.A00Q : ℚ) : ℝ) + 1) / lam, 10 * ((System.Numbers.A01Q : ℚ) : ℝ) / lam]]

/-- **The head blocks of `M_h`**: `‖(M_h)_{lj}‖ ≤ headBound l j` (Schur for `M (D + 1/10)` and
`M`, `‖D‖ ≤ 10` and `‖P‖ ≤ 1` for the second row). -/
theorem norm_Bh_le : ∀ l j, ‖Bh l j‖ ≤ headBound l j := by
  have h00 := norm_M_Cd_le
  have h01 := norm_M_le
  have hD := norm_Dh_le
  have hP := norm_headProj_le (𝕜 := ℂ) (E := E) (p := 2) S
  have hA00 : (0 : ℝ) ≤ ((System.Numbers.A00Q : ℚ) : ℝ) := (norm_nonneg _).trans h00
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · change ‖(lam : ℂ)⁻¹ • (Dh ∘L (cert.M ∘L Cd) - headProj S)‖ ≤ _
    refine (norm_smul_le ((lam : ℂ)⁻¹) (Dh ∘L (cert.M ∘L Cd) - headProj S)).trans ?_
    rw [norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hD h00 (norm_nonneg _)
        (by norm_num))) hP)) (by positivity)
  · change ‖(lam : ℂ)⁻¹ • (Dh ∘L cert.M)‖ ≤ _
    refine (norm_smul_le ((lam : ℂ)⁻¹) (Dh ∘L cert.M)).trans ?_
    rw [norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hD h01 (norm_nonneg _) (by norm_num))) (by positivity)

/-- **The blocks of the preconditioner** `‖(M_h)_{lj} P + diag(d_{lj})‖ ≤ headBound l j`: the head
and the tail parts have disjoint inputs and outputs, and every tail bound is at most `1 ≤`
`headBound l j`. -/
theorem norm_AXblock_le (l j : Fin 2) : ‖AXblock l j‖ ≤ headBound l j := by
  obtain ⟨-, -, -, -, -, -, hA00, hA01, hA10, hA11, -⟩ := System.Numbers.checks
  have hρ := ρ_le
  have ht : tailBound l j ≤ headBound l j := by
    have h1 : (1 : ℝ) ≤ ((System.Numbers.A00Q : ℚ) : ℝ) := by exact_mod_cast hA00
    have h2 : (1 : ℝ) ≤ ((System.Numbers.A01Q : ℚ) : ℝ) := by exact_mod_cast hA01
    have h3 : (1 : ℝ) ≤ (10 * ((System.Numbers.A00Q : ℚ) : ℝ) + 1) / lam := by
      have := (Rat.cast_le (K := ℝ)).2 hA10
      push_cast at this
      exact this
    have h4 : (1 : ℝ) ≤ 10 * ((System.Numbers.A01Q : ℚ) : ℝ) / lam := by
      have := (Rat.cast_le (K := ℝ)).2 hA11
      push_cast at this
      exact this
    revert l j
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [tailBound, headBound, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  have hPHP : headProj (𝕜 := ℂ) S ∘L (Bh l j ∘L headProj (𝕜 := ℂ) S) = Bh l j ∘L headProj S :=
    ContinuousLinearMap.ext fun x => headProj_Bh l j _
  refine (norm_comp_headProj_add_diagCLM_le S (Bh l j) hPHP _ (tail_bdd l j)
    (fun k hk => by rw [Pi.tailSymbol_of_mem (Finset.mem_coe.2 hk), Matrix.zero_apply])
    (norm_Bh_le l j) (fun k => norm_tailSymbol_μs_le k l j)).trans (max_le le_rfl ht)

/-- **The bound of the preconditioner** `‖A_X‖ ≤ 27.3`: the larger row sum of the block bounds. -/
theorem norm_AX_le : ‖AXs‖ ≤ ((System.Numbers.AXsQ : ℚ) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, hA00, -, -, -, hrow0, hrow1, -⟩ := System.Numbers.checks
  have h0 : (0 : ℝ) ≤ ((System.Numbers.AXsQ : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ System.Numbers.AXsQ := by norm_num [System.Numbers.AXsQ]
    exact_mod_cast this
  refine Pi.opNorm_le_of_apply_eq_sum AXs AXblock AX_apply h0 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Fin.sum_univ_two]
    refine (add_le_add (norm_AXblock_le 0 0) (norm_AXblock_le 0 1)).trans ?_
    simp only [headBound, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact_mod_cast hrow0
  · rw [Fin.sum_univ_two]
    refine (add_le_add (norm_AXblock_le 1 0) (norm_AXblock_le 1 1)).trans ?_
    simp only [headBound, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := (Rat.cast_le (K := ℝ)).2 hrow1
    push_cast at this
    exact this

end FourierDuffing.System.Certificate

end
