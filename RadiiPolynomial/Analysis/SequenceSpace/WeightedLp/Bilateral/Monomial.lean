import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Bilateral.MultilinearConvolution
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Bilateral.Quadratic

/-!
# The monomial nonlinearity of degree `d` on weighted ℓ²

Let `m : ℤ → ℝ` be a positive weight, `X = WeightedLp ℤ (WeightedScalar 𝕜 m) 2` and
`S_d(n) = ∑' k, fibreRatioSq m d n k`. These are the services of the analysis layer for the
monomial nonlinearity `a ↦ a^{⋆d}` on `X`, built on the smoothed `d`-fold convolution
`multiConvCMM` alone.

* **The symbol of a power.** For `a ∈ X` vanishing off a finite set `F`, the power
  `multiConvCoeff (fun _ : Fin e => a)` vanishes off the `e`-fold sumset of `F`, and
  `powSymbol F a ha e ∈ ℓ¹_m` is its finitely supported symbol (`finSymbol` of
  `WeightedLp/SymbolAction.lean`, `rawSymbol_powSymbol`). Under `hm : Moderate m m 1` the raw `(e + 1)`-fold convolution of
  `(a, …, h in slot i, …, a)` is the coefficient of the symbol action of `powSymbol F a ha e`
  on `h`, for every slot `i` (`multiConvCoeff_update_eq_coeff_symbolAction₀`).
* **The derivative at a finitely supported centre.** For a multiplier `τ` with
  `‖τ n‖ * √S_{e+1}(n) ≤ B`, the sum over the slots of `multiConvCMM` at
  `(a, …, h, …, a)` is `D_τ (L_β h)`, with the bounded diagonal `D_τ = diagCLM τ` and the symbol
  action `L_β` of `β = (e + 1) • powSymbol F a ha e` (`sum_multiConvCMM_update_eq`; operator form
  `sum_toContinuousLinearMap_multiConvCMM_eq`, and for the head part
  `sum_toContinuousLinearMap_headMultiConv_eq` with `D_τ = P_F`).
* **The head part.** `headMultiConv hS F = P_F` is the smoothed convolution with the indicator of
  `F` as multiplier; its multiplier bound `∑ j ∈ F, √S_d(j)` comes from the finiteness of `F`
  (`norm_tailSymbol_compl_one_mul_sqrt_le`).
* **The head bound.** For `M : X →L X` with `P_F M = M` and
  `∑_{i ∈ F} ∑_{n ∈ F} (m i ‖M_in‖ √S_d(n) / m n)² ≤ U²`, `0 ≤ U`:
  `‖M (P_F x)‖ ≤ U ∏ i, ‖x i‖` (`norm_apply_headMultiConv_le`; Cauchy–Schwarz in the head index
  with the pointwise estimate `m n ‖raw_n‖ ≤ √S_d(n) E_n` and the energy identity
  `∑ n, E_n² = ∏ i, ‖x i‖²`).
* **Head plus tail.** For a tail multiplier `τ` vanishing on `F` with `‖τ n‖ * √S_d(n) ≤ T`,
  the head and tail outputs are disjoint and `‖M ∘ P_F + P_τ‖ ≤ √(U² + T²)`
  (`norm_compContinuousMultilinearMap_headMultiConv_add_le`).

The head bound and the norm bound use the positivity of the weight only; the symbol action takes
`Moderate m m 1`.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.WeightedLp.Bilateral

section PowSymbol

variable {m : ℤ → ℝ} [PosWeight m]

/-- **The symbol of a power**: for `a` vanishing off `F`, the raw `e`-fold convolution
`multiConvCoeff (fun _ : Fin e => a)` vanishes off the `e`-fold sumset of `F`; this is its
finitely supported symbol in `ℓ¹_m`. -/
def powSymbol (F : Finset ℤ) (a : WeightedLp ℤ (WeightedScalar ℂ m) 2)
    (ha : ∀ k ∉ F, coeff a k = 0) (e : ℕ) : lpOneAlg ℤ (WeightedScalar ℂ m) :=
  finSymbol ((Fintype.piFinset fun _ : Fin e => F).image fun k => ∑ i, k i)
    (multiConvCoeff fun _ : Fin e => a) (by
      intro n hn
      exact multiConvCoeff_eq_zero_of_notMem_image_sum (fun _ : Fin e => a) (fun _ => F)
        (fun _ => ha) hn)

@[simp] theorem rawSymbol_powSymbol (F : Finset ℤ) (a : WeightedLp ℤ (WeightedScalar ℂ m) 2)
    (ha : ∀ k ∉ F, coeff a k = 0) (e : ℕ) :
    rawSymbol (powSymbol F a ha e) = multiConvCoeff fun _ : Fin e => a :=
  rawSymbol_finSymbol _ _ _

/-- **The slot bridge**: for `a` vanishing off `F` and every slot `i`, the raw `(e + 1)`-fold
convolution of `(a, …, h in slot i, …, a)` at `n` is the coefficient at `n` of the symbol action
of `powSymbol F a ha e` on `h`. -/
theorem multiConvCoeff_update_eq_coeff_symbolAction₀ (hm : Moderate m m 1) (F : Finset ℤ)
    (a : WeightedLp ℤ (WeightedScalar ℂ m) 2) (ha : ∀ k ∉ F, coeff a k = 0) {e : ℕ}
    (i : Fin (e + 1)) (h : WeightedLp ℤ (WeightedScalar ℂ m) 2) (n : ℤ) :
    multiConvCoeff (Function.update (fun _ => a) i h) n =
      coeff (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm) (powSymbol F a ha e) h)
        n := by
  rw [multiConvCoeff_update_const a h ha i n, symbolAction₀_apply, coeff_symbolSeries,
    rawSymbol_powSymbol]

end PowSymbol

section HeadMultiplier

variable {𝕜 : Type*} [NormedField 𝕜] {m : ℤ → ℝ} {d : ℕ}

/-- The indicator multiplier of `F` (the tail symbol of `1` on `(↑F)ᶜ`) satisfies the
multiplier bound with the constant `∑ j ∈ F, √S_d(j)`. -/
theorem norm_tailSymbol_compl_one_mul_sqrt_le (F : Finset ℤ) (n : ℤ) :
    ‖tailSymbol ((F : Set ℤ)ᶜ) (fun _ => (1 : 𝕜)) n‖ * √(∑' k, fibreRatioSq m d n k) ≤
      ∑ j ∈ F, √(∑' k, fibreRatioSq m d j k) := by
  rw [tailSymbol_compl_one]
  split_ifs with hn
  · rw [norm_one, one_mul]
    exact Finset.single_le_sum (f := fun j => √(∑' k, fibreRatioSq m d j k))
      (fun j _ => Real.sqrt_nonneg _) hn
  · rw [norm_zero, zero_mul]
    exact Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _

end HeadMultiplier

section HeadConv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {m : ℤ → ℝ} [PosWeight m]
  {d : ℕ}

/-- **The head part of the smoothed convolution** `P_F`: the smoothed `d`-fold convolution with
the indicator of `F` as multiplier, `coeff (P_F x) n = 1_{n ∈ F} multiConvCoeff x n`. -/
def headMultiConv (hS : ∀ n, Summable (fibreRatioSq m d n)) (F : Finset ℤ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin d => WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
      (WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :=
  multiConvCMM hS (tailSymbol ((F : Set ℤ)ᶜ) fun _ => (1 : 𝕜))
    (norm_tailSymbol_compl_one_mul_sqrt_le F)

@[simp] theorem coeff_headMultiConv (hS : ∀ n, Summable (fibreRatioSq m d n)) (F : Finset ℤ)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (n : ℤ) :
    coeff (headMultiConv hS F x) n = if n ∈ F then multiConvCoeff x n else 0 := by
  rw [headMultiConv, coeff_multiConvCMM, tailSymbol_compl_one, ite_mul, one_mul, zero_mul]

end HeadConv

section Centre

variable {m : ℤ → ℝ} [PosWeight m] (hm : Moderate m m 1) {e : ℕ}
  (hS : ∀ n, Summable (fibreRatioSq m (e + 1) n))

/-- **The symmetrized derivative of the smoothed convolution at the centre**: for `a` vanishing
off `F`, the sum over the slots `i` of the smoothed convolution of `(a, …, h in slot i, …, a)` is
the diagonal of `τ` applied to the symbol action of `(e + 1) • powSymbol F a ha e` on `h` (the
diagonal is bounded by `bddAbove_norm_of_mul_sqrt_le`). -/
theorem sum_multiConvCMM_update_eq (τ : ℤ → ℂ) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) ≤ B) (F : Finset ℤ)
    (a : WeightedLp ℤ (WeightedScalar ℂ m) 2) (ha : ∀ k ∉ F, coeff a k = 0)
    (h : WeightedLp ℤ (WeightedScalar ℂ m) 2) :
    ∑ i, multiConvCMM hS τ hB (Function.update (fun _ => a) i h) =
      diagCLM τ (bddAbove_norm_of_mul_sqrt_le hS hB)
        (symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm)
          (((e + 1 : ℕ) : ℂ) • powSymbol F a ha e) h) :=
  ext_coeff <| funext fun n => by
    simp only [coeff_sum, coeff_multiConvCMM, coeff_diagCLM, map_smul, smul_apply, coeff_smul,
      Pi.smul_apply, smul_eq_mul, multiConvCoeff_update_eq_coeff_symbolAction₀ hm F a ha,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The operator form of `sum_multiConvCMM_update_eq`: the sum over the slots of the partial
linear maps of `multiConvCMM hS τ hB` at the constant tuple `a` is `D_τ ∘ L_β` with
`β = (e + 1) • powSymbol F a ha e`. -/
theorem sum_toContinuousLinearMap_multiConvCMM_eq (τ : ℤ → ℂ) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m (e + 1) n k) ≤ B) (F : Finset ℤ)
    (a : WeightedLp ℤ (WeightedScalar ℂ m) 2) (ha : ∀ k ∉ F, coeff a k = 0) :
    ∑ i, (multiConvCMM hS τ hB).toContinuousLinearMap (fun _ => a) i =
      diagCLM τ (bddAbove_norm_of_mul_sqrt_le hS hB) ∘L
        symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm)
          (((e + 1 : ℕ) : ℂ) • powSymbol F a ha e) :=
  ContinuousLinearMap.ext fun h => by
    simp only [sum_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, ContinuousLinearMap.comp_apply]
    exact sum_multiConvCMM_update_eq hm hS τ hB F a ha h

/-- The head form: for the head part `P_F` the diagonal is the head projection,
`∑ i, P_F.toContinuousLinearMap (fun _ => a) i = P_F ∘ L_β`. -/
theorem sum_toContinuousLinearMap_headMultiConv_eq (G : Finset ℤ) (F : Finset ℤ)
    (a : WeightedLp ℤ (WeightedScalar ℂ m) 2) (ha : ∀ k ∉ F, coeff a k = 0) :
    ∑ i, (headMultiConv hS G).toContinuousLinearMap (fun _ => a) i =
      headProj (𝕜 := ℂ) G ∘L
        symbolAction₀ (p := 2) (Moderate.weightedScalar_iff.mpr hm)
          (((e + 1 : ℕ) : ℂ) • powSymbol F a ha e) :=
  sum_toContinuousLinearMap_multiConvCMM_eq hm hS _ _ F a ha

end Centre

section HeadBound

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {m : ℤ → ℝ} [PosWeight m]
  {d : ℕ} (hS : ∀ n, Summable (fibreRatioSq m d n)) (F : Finset ℤ)
  (M : WeightedLp ℤ (WeightedScalar 𝕜 m) 2 →L[𝕜] WeightedLp ℤ (WeightedScalar 𝕜 m) 2)

/-- **The head bound**: for a head-supported `M` (`P_F M = M`) and
`∑_{i ∈ F} ∑_{n ∈ F} (m i ‖M_in‖ √S_d(n) / m n)² ≤ U²`, `0 ≤ U`,
`‖M (P_F x)‖ ≤ U ∏ i, ‖x i‖` (Cauchy–Schwarz in the head index, the pointwise estimate
`mul_norm_multiConvCoeff_le` and the energy identity `hasSum_fibreEnergy`). -/
theorem norm_apply_headMultiConv_le
    (hPM : headProj (E := WeightedScalar 𝕜 m) (p := 2) F ∘L M = M) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∑ i ∈ F, ∑ n ∈ F,
      (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m d n k) / m n) ^ 2 ≤ U ^ 2)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    ‖M (headMultiConv hS F x)‖ ≤ U * ∏ i, ‖x i‖ := by
  have hy : ∀ n ∉ F, coeff (headMultiConv hS F x) n = 0 := fun n hn => by
    rw [coeff_headMultiConv, ite_eq_right hn]
  have hE (n : ℤ) : 0 ≤ fibreEnergy x n := tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ =>
    sq_nonneg _
  have hterm (i : ℤ) : ‖coeff (M (headMultiConv hS F x)) i‖ * m i ≤
      ∑ n ∈ F, (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m d n k) / m n) *
        √(fibreEnergy x n) := by
    rw [coeff_apply_of_coeff_eq_zero M hy i]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
      (PosWeight.weight_nonneg (w := m) i)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hmn := PosWeight.weight_pos (w := m) n
    have hmn' := hmn.ne'
    rw [norm_mul, coeff_headMultiConv, ite_eq_left hn]
    refine (Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (mul_norm_multiConvCoeff_le (hS n) x)
      (div_nonneg (mul_nonneg (PosWeight.weight_nonneg (w := m) i) (norm_nonneg (matrixOf M i n)))
        hmn.le))).trans_eq ?_
    · field_simp
    · ring
  have hsq : ‖M (headMultiConv hS F x)‖ ^ 2 ≤ (U * ∏ i, ‖x i‖) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := F) fun i hi => by
      rw [norm_apply_eq, coeff_eq_zero_of_headProj_comp F M hPM _ hi, norm_zero, zero_mul, sq,
        zero_mul]]
    refine (Finset.sum_le_sum (g := fun i => (∑ n ∈ F,
      (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m d n k) / m n) ^ 2) *
        ∑ n ∈ F, fibreEnergy x n) fun i _ => ?_).trans ?_
    · rw [norm_apply_eq, WeightedScalar.fiberTrivialization_weight]
      refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg (w := m) i))
        (hterm i) 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq F _ _).trans_eq ?_)
      exact congrArg _ (Finset.sum_congr rfl fun n _ => Real.sq_sqrt (hE n))
    · rw [← Finset.sum_mul, mul_pow, ← Finset.prod_pow]
      exact mul_le_mul hU (sum_le_hasSum F (fun n _ => hE n) (hasSum_fibreEnergy x))
        (Finset.sum_nonneg fun n _ => hE n) (sq_nonneg U)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hU0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) two_ne_zero).1 hsq

/-- **Head plus tail**: with the head bound `U` of `norm_apply_headMultiConv_le` and a tail
multiplier `τ` vanishing on `F` with `‖τ n‖ * √S_d(n) ≤ T`, the map
`M ∘ P_F + P_τ` has norm at most `√(U² + T²)` (the head and tail outputs are disjoint). -/
theorem norm_compContinuousMultilinearMap_headMultiConv_add_le
    (hPM : headProj (E := WeightedScalar 𝕜 m) (p := 2) F ∘L M = M) {U : ℝ}
    (hU : ∑ i ∈ F, ∑ n ∈ F,
      (m i * ‖matrixOf M i n‖ * √(∑' k, fibreRatioSq m d n k) / m n) ^ 2 ≤ U ^ 2)
    (τ : ℤ → 𝕜) (hτ : ∀ n ∈ F, τ n = 0) {T : ℝ}
    (hT : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ T) :
    ‖M.compContinuousMultilinearMap (headMultiConv hS F) + multiConvCMM hS τ hT‖ ≤
      √(U ^ 2 + T ^ 2) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  rw [add_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply]
  have hd (k : ℤ) : coeff (M (headMultiConv hS F x)) k = 0 ∨
      coeff (multiConvCMM hS τ hT x) k = 0 := by
    by_cases hk : k ∈ F
    · exact Or.inr (by rw [coeff_multiConvCMM, hτ k hk, zero_mul])
    · exact Or.inl (coeff_eq_zero_of_headProj_comp F M hPM _ hk)
  have hH := norm_apply_headMultiConv_le hS F M hPM (abs_nonneg U) (by rwa [sq_abs]) x
  have hsq : ‖M (headMultiConv hS F x) + multiConvCMM hS τ hT x‖ ^ 2 ≤
      (√(U ^ 2 + T ^ 2) * ∏ i, ‖x i‖) ^ 2 := by
    rw [norm_add_sq_of_disjoint hd, mul_pow, Real.sq_sqrt (by positivity), add_mul, ← sq_abs U]
    exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hH 2).trans_eq (mul_pow _ _ _))
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_multiConvCMM_apply_le hS τ hT x) 2).trans_eq
        (mul_pow _ _ _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    two_ne_zero).1 hsq

end HeadBound

end RadiiPolynomial.WeightedLp.Bilateral

end
