import RadiiPolynomial.Algebra.Polynomial.CompPoly.Convolution
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Bilateral.Monomial
import RadiiPolynomial.Applications.Fourier.Head
import RadiiPolynomial.Core.Monomial

/-!
# The Fourier family of degree `d` on `ℓ²`

The family is the raw Fourier coefficient map of a semilinear periodic equation with symbol `μ`,
monomial nonlinearity of degree `d` and forcing `g`:
`rawF d μ g a n = μₙ aₙ − (a^{⋆d})ₙ − gₙ`, with `(a^{⋆d})ₙ = multiConvCoeff (fun _ => a) n` the
raw `d`-fold convolution. Its scope is the bilateral weighted complex carrier
`X = WeightedLp ℤ (WeightedScalar ℂ m) 2 = ℓ²_m(ℤ; ℂ)` for every positive weight `m`
(`[PosWeight m]`), an arbitrary symbol `μ : ℤ → ℂ`, a finite head `F : Finset ℤ`, a forcing
`g : X` and an approximate head inverse `M : X →L[ℂ] X`. The nonlinearity is built on the
smoothed `d`-fold convolution of `Bilateral/MultilinearConvolution.lean` alone; there is no
product on `X` and no intermediate sequence space. Its two data are the finiteness of the fibre
sums `S_d(n) = ∑' k, fibreRatioSq m d n k` (`hS`) and a bound `T` of the tail multiplier,
`‖τₙ‖ √S_d(n) ≤ T` for `τ = tailSymbol ↑F μ` (`hT`). The symbol action at the centre takes
`hm : Moderate m m 1`; the maps, the coefficient identity, the residual and the bound of the
nonlinearity do not. The quadratic family `Applications/Fourier/Quadratic.lean` keeps its own
route through `ℓ^∞_m`; the raw preconditioner `rawA` and the head realization `headOfRaw`
(`Applications/Fourier/Head.lean`) are shared with it.

## The maps

With projections `P = headProj F`, `Q = tailProj F`, the finite-head diagonal
`Λ_H = headDiag F μ`, the head part `P_F = headMultiConv hS F` of the smoothed convolution and its
tail part `P_τ = multiConvCMM hS τ hT`:
* `rawF d μ g a : ℤ → ℂ` is a RAW coefficient family (no typed codomain);
* `G(a) = M (Λ_H a − P_F(a, …, a) − g) + Q a − P_τ(a, …, a)` is the BOUNDED preconditioned
  residual, a self-map of `X`. With `𝔅 = M ∘ P_F + P_τ` (`nonlinCMM`) it is the monomial map of
  `Core/Monomial.lean` with constant `−M g`, linear part `M Λ_H + Q` and multilinear part `−𝔅`
  (`G_eq`); its derivative `DG(a) = M Λ_H + Q − ∑ᵢ 𝔅(a, …, · in slot i, …, a)` is the monomial
  derivative (`DG_eq`);
* the coefficient identity `coeff (G a) = rawA (rawF a)` (`coeff_G`, support `supp g ⊆ F`,
  `μₙ ≠ 0` off `F`) relates them.

## The services

* **Centre and defect.** At a candidate `ā` supported in `F`, the symbol of the derivative is
  `β = d · ā^{⋆(d−1)} ∈ ℓ¹_m` (`centreSymbol`, finitely supported), and
  `DG(ā) = M Λ_H + Q − (M P + D_τ) L_β` with the bounded tail diagonal `D_τ = tailDiag ↑F μ`
  (`DG_abar`). With the head block `K_H = Λ_H − P L_β P = headBlock F μ L_β` and
  `B₀ = M K_H + Q = blockMap F μ L_β M`, the defect is the tail defect of
  `Operators/TailDefect.lean`: `DG(ā) − B₀ = −(M P L_β Q + D_τ L_β)` (`DG_sub_B0`). Only the
  symbol `β` differs from the quadratic family.
* **The bound faces.** `Y₀`: the residual `G ā` vanishes off `F ∪ S` whenever the power
  `ā^{⋆d}` vanishes off `S` (`coeff_G_abar_eq_zero`), so `‖G ā‖²` is a finite sum
  (`norm_sq_G_abar`). `Z₀`: `I − B₀ = P − M K_H`. `Z₁`: the tail-defect bound
  (`norm_DG_sub_B0_le`, UPPER). The nonlinearity: `‖𝔅‖ ≤ √(U² + T²)` with the head bound `U`
  of `Bilateral/Monomial.lean` (`norm_id_compContinuousMultilinearMap_le_of_bounds`, UPPER),
  in the form of the curvature hypothesis of `monomial_radii_theorem_local`.
* **The head certificate.** `Cert F μ hm e` packages a candidate supported in `F`, a head
  matrix with `P M = M` and the three head numbers `Z₀`, `H` (at the symbol `β` of degree
  `e + 1`) and `U` with their bounds; the forcing, tail and radius hypotheses stay with the
  consuming theorem.
* **Existence and transfer of zeros.** One application of `monomial_radii_theorem_local`
  (`A = id`, `A† = B₀`, curvature `Z₂(r) = d K H_{d−1}(ρ + r, ρ)` with `ρ ≥ ‖ā‖`) gives a unique
  zero of `G` in the ball (`existsUnique_G`). The radii inequality gives `‖P − M K_H‖ < 1`,
  so `P M` detects zero on the head range. With `supp g ⊆ F` and `μₙ ≠ 0` off `F`,
  `coeff_G` identifies the zeros of `G` with the raw zeros
  (`WeightedLp.eq_zero_iff_of_coeff_eq_headBlock`). The unique zero then transports
  to a unique raw zero in the ball (`existsUnique_rawF`).
* **The nonlinearity as a polynomial.** For `a` with absolutely summable coefficients the raw
  power is the raw convolution polynomial of `X₀ ^ d` in one unknown,
  `(a^{⋆d})ₙ = rawEval (X₀ ^ d) (fun _ => coeff a) n` at every degree `d` and `n`
  (`multiConvCoeff_eq_rawEval_X_pow`), so the transfer and reality theorems of the polynomial
  faces apply to the zeros of this family.
-/

open scoped ENNReal NNReal DiscreteConvolution

noncomputable section

namespace RadiiPolynomial.Fourier.Monomial

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral

/-- The carrier `ℓ²_m(ℤ; ℂ)` of a weight `m`. -/
local notation "X[" m "]" => WeightedLp ℤ (WeightedScalar ℂ m) 2

variable {m : ℤ → ℝ} [PosWeight m]

/-! ### A. The maps and the coefficient identity -/

section Maps

/-- **The raw Fourier map** `F_raw(a)ₙ = μₙ aₙ − (a^{⋆d})ₙ − gₙ` (raw codomain, no typed
space). -/
def rawF (d : ℕ) (μ : ℤ → ℂ) (g : X[m]) (a : X[m]) (n : ℤ) : ℂ :=
  μ n * coeff a n - multiConvCoeff (fun _ : Fin d => a) n - coeff g n

variable {d : ℕ} (hS : ∀ n, Summable (fibreRatioSq m d n)) (F : Finset ℤ) (μ : ℤ → ℂ) {T : ℝ}
  (hT : ∀ n, ‖tailSymbol (F : Set ℤ) μ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ T)
  (M : X[m] →L[ℂ] X[m]) (g : X[m])

/-- **The preconditioned nonlinearity** `𝔅 = M ∘ P_F + P_τ`: the head part of the smoothed
convolution followed by `M`, plus its tail part with the multiplier `τ = tailSymbol ↑F μ`. -/
def nonlinCMM : X[m] [×d]→L[ℂ] X[m] :=
  M.compContinuousMultilinearMap (headMultiConv hS F) +
    multiConvCMM hS (tailSymbol (F : Set ℤ) μ) hT

/-- **The bounded self-map** `G(a) = M (Λ_H a − P_F(a, …, a) − g) + Q a − P_τ(a, …, a)`. -/
def G (a : X[m]) : X[m] :=
  M (headDiag F μ a - headMultiConv hS F (fun _ => a) - g) + tailProj (𝕜 := ℂ) F a -
    multiConvCMM hS (tailSymbol (F : Set ℤ) μ) hT (fun _ => a)

/-- `G` is the monomial map with constant `−M g`, linear part `M Λ_H + Q` and multilinear part
`−𝔅`. -/
theorem G_eq (a : X[m]) :
    G hS F μ hT M g a = monomialMap (-M g) (M ∘L headDiag F μ + tailProj (𝕜 := ℂ) F)
      (-nonlinCMM hS F μ hT M) a := by
  simp only [G, monomialMap, nonlinCMM, neg_apply, add_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- The derivative, slot by slot: `DG(a) = M Λ_H + Q − ∑ᵢ 𝔅(a, …, · in slot i, …, a)`. -/
def DG (a : X[m]) : X[m] →L[ℂ] X[m] :=
  M ∘L headDiag F μ + tailProj (𝕜 := ℂ) F -
    ∑ i, (nonlinCMM hS F μ hT M).toContinuousLinearMap (fun _ => a) i

/-- The derivative expression is the monomial derivative of `G_eq`. -/
theorem DG_eq (a : X[m]) : DG hS F μ hT M a =
    monomialDeriv (M ∘L headDiag F μ + tailProj (𝕜 := ℂ) F) (-nonlinCMM hS F μ hT M) a := by
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [DG, monomialDeriv, sub_apply, add_apply,
    sum_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    neg_apply, Finset.sum_neg_distrib]
  abel

/-- **The coefficient identity** `coeff (G a) = A_raw (F_raw a)`: the head part reads the forcing
through `supp g ⊆ F`, the tail part inverts `μ` off `F`. -/
theorem coeff_G (hg : ∀ k ∉ F, coeff g k = 0) (hμ : ∀ k ∉ F, μ k ≠ 0) (a : X[m]) :
    coeff (G hS F μ hT M g a) = rawA F μ M (rawF d μ g a) := by
  have hH : headOfRaw F (rawF d μ g a) = headDiag F μ a - headMultiConv hS F (fun _ => a) - g :=
    ext_coeff <| funext fun k => by
      rw [coeff_headOfRaw, coeff_sub, coeff_sub, Pi.sub_apply, Pi.sub_apply, coeff_headDiag,
        coeff_headMultiConv]
      by_cases hk : k ∈ F
      · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, rawF]
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, hg k hk, sub_zero, sub_zero]
  funext n
  rw [rawA, hH]
  simp only [G, coeff_add, coeff_sub, Pi.add_apply, Pi.sub_apply, coeff_tailProj,
    coeff_multiConvCMM]
  by_cases hn : n ∈ F
  · rw [ite_eq_left hn, tailSymbol_of_mem (Finset.mem_coe.2 hn), zero_mul, zero_mul, add_zero,
      sub_zero]
  · rw [ite_eq_right hn, tailSymbol_of_notMem (fun h => hn (Finset.mem_coe.1 h)), rawF, hg n hn,
      sub_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ (hμ n hn), one_mul, add_sub_assoc]

end Maps

/-! ### B. The centre and the defect identity -/

section Centre

/-- **The symbol of the derivative at a finitely supported centre** `β = (e + 1) · ā^{⋆e}` in
`ℓ¹_m` (degree `e + 1`). -/
def centreSymbol (F : Finset ℤ) (a : X[m]) (ha : ∀ k ∉ F, coeff a k = 0) (e : ℕ) :
    lpOneAlg ℤ (WeightedScalar ℂ m) :=
  ((e + 1 : ℕ) : ℂ) • powSymbol F a ha e

/-- The raw coefficients of the centre symbol: `βₙ = (e + 1) (a^{⋆e})ₙ`. -/
@[simp] theorem rawSymbol_centreSymbol (F : Finset ℤ) (a : X[m]) (ha : ∀ k ∉ F, coeff a k = 0)
    (e : ℕ) (n : ℤ) :
    rawSymbol (centreSymbol F a ha e) n =
      ((e + 1 : ℕ) : ℂ) * multiConvCoeff (fun _ : Fin e => a) n := by
  rw [centreSymbol, rawSymbol_smul, Pi.smul_apply, rawSymbol_powSymbol, smul_eq_mul]

variable (hm : Moderate m m 1) {e : ℕ} (hS : ∀ n, Summable (fibreRatioSq m (e + 1) n))
  (F : Finset ℤ) (μ : ℤ → ℂ) {T : ℝ}
  (hT : ∀ n, ‖tailSymbol (F : Set ℤ) μ n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) ≤ T)
  (M : X[m] →L[ℂ] X[m])

/-- **The derivative at the centre**: for `supp ā ⊆ F` and `β = (e + 1) · ā^{⋆e}`,
`DG(ā) = M Λ_H + Q − (M P + D_τ) L_β`, with the tail diagonal `D_τ = tailDiag ↑F μ` (bounded by
`bddAbove_norm_of_mul_sqrt_le`). -/
theorem DG_abar {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0) :
    DG hS F μ hT M ā = M ∘L headDiag F μ + tailProj (𝕜 := ℂ) F -
      (M ∘L headProj (𝕜 := ℂ) F + tailDiag (E := WeightedScalar ℂ m) (p := 2) (F : Set ℤ) μ
        (bddAbove_norm_of_mul_sqrt_le hS hT)) ∘L
        symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e) := by
  have hsum : ∑ i, (nonlinCMM hS F μ hT M).toContinuousLinearMap (fun _ => ā) i =
      M ∘L ∑ i, (headMultiConv hS F).toContinuousLinearMap (fun _ => ā) i +
        ∑ i, (multiConvCMM hS (tailSymbol (F : Set ℤ) μ) hT).toContinuousLinearMap
          (fun _ => ā) i := by
    refine ContinuousLinearMap.ext fun h => ?_
    simp only [nonlinCMM, sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, map_sum, Finset.sum_add_distrib]
  rw [DG, hsum, sum_toContinuousLinearMap_headMultiConv_eq hm hS F F ā hā,
    sum_toContinuousLinearMap_multiConvCMM_eq hm hS _ hT F ā hā, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc]
  rfl

/-- **The defect identity** `DG(ā) − B₀ = −(M P L_β Q + D_τ L_β)`: the full shared-input tail
defect at a head-supported centre, at the symbol `β = (e + 1) · ā^{⋆e}`. -/
theorem DG_sub_B0 {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0) :
    DG hS F μ hT M ā - blockMap F μ
        (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) M =
      -tailDefect (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e) F M
        (tailSymbol (F : Set ℤ) μ) (bddAbove_norm_of_mul_sqrt_le hS hT) := by
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [DG_abar hm hS F μ hT M hā, blockMap, headBlock, tailDefect,
    tailProj_eq_id_sub_headProj, tailDiag, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_sub]
  abel

end Centre

/-! ### C. The bound faces -/

section Bounds

variable (hm : Moderate m m 1) {e : ℕ} (hS : ∀ n, Summable (fibreRatioSq m (e + 1) n))
  (F : Finset ℤ) (μ : ℤ → ℂ) {T : ℝ}
  (hT : ∀ n, ‖tailSymbol (F : Set ℤ) μ n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) ≤ T)
  (M : X[m] →L[ℂ] X[m])

/-- **The `Z₁` face** (UPPER): the tail-defect bound `norm_tailDefect_le` at the composed head
bound `H` and a bound `R` of the tail symbol (`C = 1`; `0 ≤ R` follows from `hR`). -/
theorem norm_DG_sub_B0_le {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0)
    (hPM : headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) F ∘L M = M) {H R : ℝ}
    (hH : ‖M ∘L headProj (𝕜 := ℂ) F ∘L
      symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e) ∘L
        tailProj (𝕜 := ℂ) F‖ ≤ H)
    (hR : ∀ k, ‖tailSymbol (F : Set ℤ) μ k‖ ≤ R) :
    ‖DG hS F μ hT M ā - blockMap F μ
        (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) M‖ ≤
      √(H ^ 2 + (R * 1 * ‖centreSymbol F ā hā e‖) ^ 2) := by
  rw [DG_sub_B0 hm hS F μ hT M hā, norm_neg]
  exact norm_tailDefect_le (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e) F M
    (tailSymbol (F : Set ℤ) μ) (bddAbove_norm_of_mul_sqrt_le hS hT) hPM
    (fun k hk => tailSymbol_of_mem (Finset.mem_coe.2 hk)) hH
    (norm_tail_term_le_of_bound (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e) _ _
      hR ((norm_nonneg _).trans (hR 0)))

end Bounds

section Residual

variable {d : ℕ} (hS : ∀ n, Summable (fibreRatioSq m d n)) (F : Finset ℤ) (μ : ℤ → ℂ) {T : ℝ}
  (hT : ∀ n, ‖tailSymbol (F : Set ℤ) μ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ T)
  (M : X[m] →L[ℂ] X[m]) (g : X[m])

/-- **The bound of the nonlinearity** (UPPER): with the head bound
`∑_{i ∈ F} ∑_{n ∈ F} (m i ‖M_in‖ √S_d(n) / m n)² ≤ U²` and the tail bound `T`,
`‖id ∘ (−𝔅)‖ ≤ √(U² + T²)`: the curvature hypothesis of `monomial_radii_theorem_local` at
`A = id`. -/
theorem norm_id_compContinuousMultilinearMap_le_of_bounds
    (hPM : headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) F ∘L M = M) {U : ℝ}
    (hU : ∑ i ∈ F, ∑ n ∈ F,
      (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m d n k) / m n) ^ 2 ≤ U ^ 2) :
    ‖(ContinuousLinearMap.id ℂ X[m]).compContinuousMultilinearMap (-nonlinCMM hS F μ hT M)‖ ≤
      √(U ^ 2 + T ^ 2) := by
  have hid : (ContinuousLinearMap.id ℂ X[m]).compContinuousMultilinearMap
      (-nonlinCMM hS F μ hT M) = -nonlinCMM hS F μ hT M := by
    ext x
    rfl
  rw [hid, norm_neg]
  exact norm_compContinuousMultilinearMap_headMultiConv_add_le hS F M hPM hU _
    (fun n hn => tailSymbol_of_mem (Finset.mem_coe.2 hn)) hT

/-- **Finite support of the residual**: if the power `ā^{⋆d}` vanishes off `S`, then `G ā`
vanishes off `F ∪ S` (`P M = M`, `supp ā ⊆ F`). -/
theorem coeff_G_abar_eq_zero
    (hPM : headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) F ∘L M = M)
    {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0) {S : Finset ℤ}
    (hpow : ∀ n ∉ S, multiConvCoeff (fun _ : Fin d => ā) n = 0) {n : ℤ} (hn : n ∉ F ∪ S) :
    coeff (G hS F μ hT M g ā) n = 0 := by
  have hnF : n ∉ F := fun h => hn (Finset.mem_union_left _ h)
  have hnS : n ∉ S := fun h => hn (Finset.mem_union_right _ h)
  simp only [G, coeff_add, coeff_sub, Pi.add_apply, Pi.sub_apply, coeff_tailProj,
    coeff_multiConvCMM, hpow n hnS, mul_zero, ite_eq_right hnF, hā n hnF,
    coeff_eq_zero_of_headProj_comp F M hPM _ hnF, add_zero, sub_zero]

/-- **The `Y₀` face, exact**: `‖G ā‖² = ∑_{n ∈ F ∪ S} ‖coeff (G ā) n‖² m_n²`, a finite sum, when
the power `ā^{⋆d}` vanishes off `S`. -/
theorem norm_sq_G_abar (hPM : headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) F ∘L M = M)
    {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0) {S : Finset ℤ}
    (hpow : ∀ n ∉ S, multiConvCoeff (fun _ : Fin d => ā) n = 0) :
    ‖G hS F μ hT M g ā‖ ^ 2 = ∑ n ∈ F ∪ S, ‖coeff (G hS F μ hT M g ā) n‖ ^ 2 * m n ^ 2 := by
  rw [norm_sq_eq_tsum, tsum_eq_sum fun n hn => by
    rw [norm_apply_eq, coeff_G_abar_eq_zero hS F μ hT M g hPM hā hpow hn, norm_zero, zero_mul, sq,
      zero_mul]]
  exact Finset.sum_congr rfl fun n _ => by
    rw [norm_apply_eq, WeightedScalar.fiberTrivialization_weight, mul_pow]

end Residual

/-! ### D. The head certificate -/

section Certificate

/-- **The head certificate** of degree `e + 1` (any finite head `F`, symbol `μ` and weight `m`
with `hm : Moderate m m 1`): the candidate `ā` supported in `F`, the head matrix `M` with
`P M = M`, the numbers `Z₀` (head block) and `H` (composed leakage) at the symbol
`β = (e + 1) · ā^{⋆e}`, and the head bound `U` of the nonlinearity. -/
structure Cert (F : Finset ℤ) (μ : ℤ → ℂ) {m : ℤ → ℝ} [PosWeight m] (hm : Moderate m m 1)
    (e : ℕ) where
  /-- The candidate. -/
  abar : X[m]
  /-- The head matrix. -/
  M : X[m] →L[ℂ] X[m]
  /-- The `Z₀` number. -/
  Z₀ : ℝ
  /-- The composed-leakage number of `Z₁`. -/
  H : ℝ
  /-- The head number of the bound of the nonlinearity. -/
  U : ℝ
  abar_supp : ∀ k ∉ F, coeff abar k = 0
  hPM : headProj (𝕜 := ℂ) (E := WeightedScalar ℂ m) (p := 2) F ∘L M = M
  hZ₀ : ‖headProj F - M ∘L headBlock F μ (symbolAction₀ (p := 2)
    (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F abar abar_supp e))‖ ≤ Z₀
  hH : ‖M ∘L headProj F ∘L symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm)
    (centreSymbol F abar abar_supp e) ∘L tailProj F‖ ≤ H
  hU : ∑ i ∈ F, ∑ n ∈ F,
    (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) / m n) ^ 2 ≤ U ^ 2

end Certificate

/-! ### E. Existence and the transfer of zeros -/

section Existence

variable (hm : Moderate m m 1) {e : ℕ} (hS : ∀ n, Summable (fibreRatioSq m (e + 1) n))
  (F : Finset ℤ) (μ : ℤ → ℂ) {T : ℝ}
  (hT : ∀ n, ‖tailSymbol (F : Set ℤ) μ n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) ≤ T)
  (M : X[m] →L[ℂ] X[m]) (g : X[m])

/-- **A unique zero of `G`** from the monomial radii theorem (`A = id`, `A† = B₀`), with the
curvature `Z₂(r) = (e + 1) K H_e(ρ + r, ρ)`. -/
theorem existsUnique_G {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0) {Y₀ Z₀ Z₁ K ρ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G hS F μ hT M g ā‖ ≤ Y₀)
    (hZ₀ : ‖headProj (𝕜 := ℂ) F - M ∘L headBlock F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e))‖ ≤ Z₀)
    (hZ₁ : ‖DG hS F μ hT M ā - blockMap F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) M‖ ≤
        Z₁)
    (hK : ‖(ContinuousLinearMap.id ℂ X[m]).compContinuousMultilinearMap
      (-nonlinCMM hS F μ hT M)‖ ≤ K) (hρ : ‖ā‖ ≤ ρ)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁
      (fun r => ((e + 1 : ℕ) : ℝ) * K * powDivDiff (ρ + r) ρ e) r₀ < 0) :
    ∃! a ∈ Metric.closedBall ā r₀, G hS F μ hT M g a = 0 := by
  simp_rw [G_eq hS F μ hT M g] at hY₀ ⊢
  refine monomial_radii_theorem_local
    (A := ContinuousLinearMap.id ℂ X[m])
    (A_dagger := blockMap F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) M)
    hr₀ hY₀ ?_ ?_ hK hρ hrad fun _ _ h => h
  · rwa [ContinuousLinearMap.id_comp, id_sub_blockMap]
  · rwa [ContinuousLinearMap.id_comp, ← DG_eq, norm_sub_rev]

/-- **A unique raw zero of the Fourier map in the ball** (generic `F`, `μ`, `m`, degree `e + 1`):
the zero of `G` from `existsUnique_G`, transferred using `Z₀ < 1` (from `p(r₀) < 0`),
projected head detection (`eq_zero_of_headProj_eq_of_norm_lt_one`), the raw-zero equivalence
from the solver identity `coeff_G` (`eq_zero_iff_of_coeff_eq_headBlock`), and
the exact equivalence of the returned and raw zero predicates. -/
theorem existsUnique_rawF {ā : X[m]} (hā : ∀ k ∉ F, coeff ā k = 0)
    (hg : ∀ k ∉ F, coeff g k = 0) (hμ : ∀ k ∉ F, μ k ≠ 0) {Y₀ Z₀ Z₁ K ρ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hY₀ : ‖G hS F μ hT M g ā‖ ≤ Y₀)
    (hZ₀ : ‖headProj (𝕜 := ℂ) F - M ∘L headBlock F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e))‖ ≤ Z₀)
    (hZ₁ : ‖DG hS F μ hT M ā - blockMap F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) M‖ ≤
        Z₁)
    (hK : ‖(ContinuousLinearMap.id ℂ X[m]).compContinuousMultilinearMap
      (-nonlinCMM hS F μ hT M)‖ ≤ K) (hρ : ‖ā‖ ≤ ρ)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁
      (fun r => ((e + 1 : ℕ) : ℝ) * K * powDivDiff (ρ + r) ρ e) r₀ < 0) :
    ∃! a ∈ Metric.closedBall ā r₀, rawF (e + 1) μ g a = 0 := by
  have hlt : ‖headProj (𝕜 := ℂ) F - M ∘L headBlock F μ
      (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e))‖ <
        1 := by
    have hY0 : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
    have hZ10 : 0 ≤ Z₁ := (norm_nonneg _).trans hZ₁
    have hZ20 : 0 ≤ ((e + 1 : ℕ) : ℝ) * K * powDivDiff (ρ + r₀) ρ e := by
      have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hK))
        (powDivDiff_nonneg (add_nonneg hρ0 hr₀.le) hρ0 e)
    have h := general_radii_poly_neg_implies_Z_lt_one hY0 hr₀ hrad
    simp only [Z_bound_general] at h
    nlinarith [mul_nonneg hZ20 hr₀.le]
  refine (existsUnique_congr fun a => and_congr_right fun _ => ?_).mp
    (existsUnique_G hm hS F μ hT M g hā hr₀ hY₀ hZ₀ hZ₁ hK hρ hrad)
  exact (eq_zero_iff_of_coeff_eq_headBlock F μ M
    (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (centreSymbol F ā hā e)) hμ hlt
    (coeff_headOfRaw F)
    (fun a k => congrFun (coeff_G hS F μ hT M g hg hμ a) k) a)

end Existence

/-! ### F. The nonlinearity as a polynomial -/

section Polynomial

open MvPolyBridge

/-- **The monomial nonlinearity is polynomial evaluation at `X₀ ^ d`**: for `a` with absolutely
summable coefficients, `(a^{⋆d})ₙ = rawEval (X₀ ^ d) (fun _ => coeff a) n` at every degree `d`
and `n`. -/
theorem multiConvCoeff_eq_rawEval_X_pow {a : X[m]} (ha : Summable fun n => ‖coeff a n‖) :
    ∀ (d : ℕ) (n : ℤ), multiConvCoeff (fun _ : Fin d => a) n =
      PolynomialFace.rawEval ((CompPoly.X 0 : CompPoly 1) ^ d) (fun _ => coeff a) n := by
  have hrec (e : ℕ) (n : ℤ) : multiConvCoeff (fun _ : Fin (e + 1) => a) n =
      ∑' j, coeff a j * multiConvCoeff (fun _ : Fin e => a) (n - j) := by
    have hc : (Fin.cons a fun _ : Fin e => a : Fin (e + 1) → X[m]) = fun _ => a :=
      Fin.cons_self_tail (fun _ : Fin (e + 1) => a)
    rw [← hc]
    exact multiConvCoeff_cons a _ (hc ▸ summable_prod_coeff_of_summable_norm _ (fun _ => ha) n)
  have h0 (n : ℤ) : multiConvCoeff (fun _ : Fin 0 => a) n =
      (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) n := by
    rw [multiConvCoeff_eq_coeff_prod _ (fun i => i.elim0) (fun i => i.elim0) n,
      Fin.prod_univ_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  intro d
  induction d with
  | zero =>
    intro n
    rw [h0]
    change _ = (Pi.single 0 (algebraMap ℝ ℂ ((1 : ℚ) : ℝ)) : ℤ → ℂ) n
    rw [Rat.cast_one, map_one]
  | succ e ih =>
    intro n
    rw [hrec]
    rcases e with _ | e
    · simp_rw [h0]
      change _ = coeff a n
      rw [tsum_eq_single n fun j hj => by rw [Pi.single_eq_of_ne (sub_ne_zero.2 hj.symm), mul_zero],
        sub_self, Pi.single_eq_same, mul_one]
    · simp_rw [ih]
      change _ = (PolynomialFace.rawEval ((CompPoly.X 0 : CompPoly 1) ^ (e + 1))
        (fun _ => coeff a) ⋆ᵣ₊ coeff a) n
      rw [_root_.DiscreteConvolution.addRingConvolution_comm,
        RadiiPolynomial.DiscreteConvolution.addRingConvolution_apply_sub]

end Polynomial

end RadiiPolynomial.Fourier.Monomial

end
