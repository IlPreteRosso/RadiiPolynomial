import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Primitive
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ComplexEvaluation
import RadiiPolynomial.Analysis.NormedAlgebra.AnchoredPrimitive

/-!
# The affine family of substitutions from the Taylor algebra to the bilateral Chebyshev algebra

Complex scalars. The source is the Taylor algebra `lpOneAlg ℕ (geomFiber ℂ ρ)` (`ρ > 0`), with
the primitive `lpOneAlg.geomPrimitive ρ` (`e_n ↦ (n + 1)⁻¹ e_(n+1)`); the target is the bilateral
Chebyshev algebra `lpOneAlg ℤ (geomFiberZ ℂ μ)` (`1 ≤ μ`), with the primitive
`lpOneAlg.chebPrimitive μ` anchored at `-1` and the evaluation `lpOneAlg.chebEval μ` on
`[-1, 1]`. In the bilateral convention `T_n = (e_n + e_(-n))/2`, so `T₀ + T₁ = e₀ + ½ (e₁ + e₋₁)`.
For `β : ℂ` with `‖β‖ (1 + μ) ≤ ρ`, the substitution `affineSubst` sends the Taylor generator
`e₁` to `β (T₀ + T₁)`, the Chebyshev element of the function `s ↦ β (1 + s)`.

Contents (namespace `RadiiPolynomial.CrossGeometry`):

* The element `affineBase μ = (T₀ + T₁)/2 = ½ e₀ + ¼ (e₁ + e₋₁)`: its coefficients
  `toRealSeq_affineBase`, its norm `norm_affineBase` (`(1 + μ)/2`, every `μ > 0`), its reflection
  invariance `refl_affineBase`, `refl_affineBase_pow`, and its evaluation `chebEval_affineBase`
  (`(1 + s)/2`) and `chebEval_affineBase_pow` (`((1 + s)/2)ⁿ` on `[-1, 1]`).
* The generator image `affineGen μ β = β (T₀ + T₁)`, with `affineGen_eq_smul`, `norm_affineGen`
  (`‖β‖ (1 + μ)`, every `μ > 0`), `refl_affineGen`, and the bridge
  `affineGen_one_eq_chebPrimitive_one` (`affineGen μ 1 = J 1`) to the unit value
  `lpOneAlg.chebPrimitive_one` of `Chebyshev/AnchoredPrimitive`. The target power law of the
  criterion is `lpOneAlg.chebPrimitive_pow` of `Chebyshev/ComplexEvaluation`.
* The substitution `affineSubst h : lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ)`,
  `h : ‖β‖ (1 + μ) ≤ ρ`: the geometric lift `geomAeval_of_norm_le` at `affineGen μ β`. Its laws:
  `affineSubst_gen`, `affineSubst_single` (`e_n ↦ (affineGen μ β)ⁿ`), the contractive bound
  `norm_affineSubst_apply_le`, the reflection invariance of its range `refl_affineSubst`, the
  evaluation `chebEval_affineSubst_single` (`(β (1 + s))ⁿ` on `[-1, 1]`), the generator equation
  `affineSubst_geomPrimitive_one` (`φ (J_T 1) = β • J_C 1`), and the primitive identity
  `smul_chebPrimitive_comp_affineSubst`: `β • (J_C ∘ φ) = φ ∘ J_T` for every admissible `β`,
  `β = 0` included, proved by the anchored-primitive criterion
  `AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`.
* The classification of contractive intertwiners. `ne_zero_and_map_gen_eq_inv_smul_of_comp_eq_smul`:
  a continuous algebra homomorphism `φ` with `J_C ∘ φ = λ • (φ ∘ J_T)` has `λ ≠ 0` and
  `φ e₁ = λ⁻¹ • (T₀ + T₁)` (the unit forces the generator image; through the criterion's unit
  face). `adm_of_contractive`: a contractive `φ` with `φ e₁ = affineGen μ β` has
  `‖β‖ (1 + μ) ≤ ρ`. `eq_affineSubst_of_intertwines`: a contractive intertwiner is `affineSubst`
  at `β = λ⁻¹`.

Hypotheses. `[Fact (1 ≤ μ)]` wherever a product, a power, the reflection, an algebra
homomorphism into the Chebyshev algebra or `chebPrimitive` appears (the Banach algebra structure
of the bilateral algebra needs it); `affineBase`, `affineGen`, their coefficients and norms hold
for every `μ > 0`. The admissibility inequality `‖β‖ (1 + μ) ≤ ρ` is a supplied hypothesis of the
construction and its laws; no `ρ ≥ 1` is assumed.

Consumed by `CrossGeometry/AffineProduct` and, through it, by `Examples/BBM/Dilation`.
-/

noncomputable section

namespace RadiiPolynomial

open Set

namespace CrossGeometry

/-! ### The element `(T₀ + T₁)/2` -/

section Base

variable (μ : PosReal)

/-- The element `(T₀ + T₁)/2 = ½ e₀ + ¼ (e₁ + e₋₁)` of the bilateral Chebyshev algebra. -/
def affineBase : lpOneAlg ℤ (geomFiberZ ℂ μ) :=
  (1 / 2 : ℂ) • lpOneAlg.single 0 1 + (1 / 4 : ℂ) • (lpOneAlg.single 1 1 + lpOneAlg.single (-1) 1)

/-- The coefficients of `affineBase μ`: `½` at `0`, `¼` at `±1`. -/
theorem toRealSeq_affineBase (m : ℤ) :
    lpOneAlg.toRealSeq (affineBase μ) m
      = (if m = 0 then 1 / 2 else 0) + (if m = 1 then 1 / 4 else 0)
        + (if m = -1 then 1 / 4 else 0) := by
  simp only [affineBase, lpOneAlg.toRealSeq_add, lpOneAlg.toRealSeq_smul, Pi.add_apply,
    Pi.smul_apply, lpOneAlg.toRealSeq_single, smul_eq_mul]
  split_ifs <;> first | omega | norm_num

/-- `‖affineBase μ‖ = (1 + μ)/2` for every `μ > 0`. -/
theorem norm_affineBase : ‖affineBase μ‖ = (1 + (μ : ℝ)) / 2 := by
  rw [lpOneAlg.norm_eq_tsum]
  have hterm : ∀ m : ℤ,
      ‖(affineBase μ) m‖ = ‖lpOneAlg.toRealSeq (affineBase μ) m‖ * (μ : ℝ) ^ m.natAbs :=
    fun m => by rw [lpOneAlg.norm_eq_abs_toReal_mul_weight, geomFiberZ_weight]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := {-1, 0, 1})]
  · norm_num [Finset.sum_insert, toRealSeq_affineBase]
    ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [toRealSeq_affineBase, ite_eq_right hm.2.1, ite_eq_right hm.2.2, ite_eq_right hm.1]
    simp

/-- `chebEval μ (affineBase μ) s = (1 + s)/2` for every real `s`: the series has three terms. -/
theorem chebEval_affineBase (ξ : ℝ) :
    lpOneAlg.chebEval μ (affineBase μ) ξ = (((1 + ξ) / 2 : ℝ) : ℂ) := by
  rw [lpOneAlg.chebEval, tsum_eq_sum (s := {-1, 0, 1})]
  · norm_num [Finset.sum_insert, toRealSeq_affineBase, chebTComplex, Polynomial.Chebyshev.T_neg,
      Polynomial.Chebyshev.T_one]
    ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [toRealSeq_affineBase, ite_eq_right hm.2.1, ite_eq_right hm.2.2, ite_eq_right hm.1]
    simp

variable [Fact (1 ≤ (μ : ℝ))]

/-- `affineBase μ` is reflection-fixed. -/
theorem refl_affineBase :
    lpOneAlg.refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) (affineBase μ) = affineBase μ := by
  rw [affineBase, map_add, map_smul, map_smul, map_add, lpOneAlg.refl_single, lpOneAlg.refl_single,
    lpOneAlg.refl_single, neg_zero, neg_neg, add_comm (lpOneAlg.single (-1) 1)]

/-- Every power of `affineBase μ` is reflection-fixed. -/
theorem refl_affineBase_pow (n : ℕ) :
    lpOneAlg.refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) (affineBase μ ^ n) = affineBase μ ^ n := by
  rw [map_pow, refl_affineBase]

/-- `chebEval μ (affineBase μ ^ n) s = ((1 + s)/2)ⁿ` for `s ∈ [-1, 1]` (through the angle
evaluation, an algebra homomorphism). -/
theorem chebEval_affineBase_pow (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    lpOneAlg.chebEval μ (affineBase μ ^ n) ξ = (((1 + ξ) / 2 : ℝ) : ℂ) ^ n := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Real.cos φ = ξ := ⟨Real.arccos ξ, Real.cos_arccos hξ.1 hξ.2⟩
  rw [← lpOneAlg.circleEval_eq_chebEval_cos μ (refl_affineBase_pow μ n), map_pow,
    lpOneAlg.circleEval_eq_chebEval_cos μ (refl_affineBase μ), chebEval_affineBase μ (Real.cos φ)]

end Base

/-! ### The generator image `β (T₀ + T₁)` -/

section Gen

variable (μ : PosReal)

/-- The generator image `β (T₀ + T₁) = (2β) • affineBase μ`. -/
def affineGen (β : ℂ) : lpOneAlg ℤ (geomFiberZ ℂ μ) := (2 * β) • affineBase μ

/-- `affineGen μ β = β • affineGen μ 1`. -/
theorem affineGen_eq_smul (β : ℂ) : affineGen μ β = β • affineGen μ 1 := by
  rw [affineGen, affineGen, smul_smul, mul_one, mul_comm]

/-- `‖affineGen μ β‖ = ‖β‖ (1 + μ)` for every `μ > 0` and every complex `β`. -/
theorem norm_affineGen (β : ℂ) : ‖affineGen μ β‖ = ‖β‖ * (1 + (μ : ℝ)) := by
  rw [affineGen, norm_smul, norm_mul, norm_affineBase, Complex.norm_two]
  ring

variable [Fact (1 ≤ (μ : ℝ))]

/-- `affineGen μ β` is reflection-fixed. -/
theorem refl_affineGen (β : ℂ) :
    lpOneAlg.refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) (affineGen μ β) = affineGen μ β := by
  rw [affineGen, map_smul, refl_affineBase]

/-- `affineGen μ 1 = chebPrimitive μ 1`: the generator image at `β = 1` is the unit value of the
anchored Chebyshev primitive, `T₀ + T₁`. -/
theorem affineGen_one_eq_chebPrimitive_one : affineGen μ 1 = lpOneAlg.chebPrimitive μ 1 := by
  rw [lpOneAlg.chebPrimitive_one, affineGen, affineBase, smul_add, smul_smul, smul_smul]
  norm_num

end Gen

/-! ### The substitution -/

section Subst

variable {μ ρ : PosReal} [Fact (1 ≤ (μ : ℝ))] {β : ℂ}

/-- **The affine substitution** `e₁ ↦ β (T₀ + T₁)`, from the Taylor algebra of radius `ρ` to the
bilateral Chebyshev algebra, under `‖β‖ (1 + μ) ≤ ρ`: the geometric lift at constant `1`. -/
def affineSubst (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) :
    lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ) :=
  lpOneAlg.geomAeval_of_norm_le ℂ ρ (affineGen μ β) ((norm_affineGen μ β).trans_le h)

/-- `affineSubst h e₁ = affineGen μ β`. -/
theorem affineSubst_gen (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) :
    affineSubst h (lpOneAlg.single 1 1) = affineGen μ β :=
  lpOneAlg.geomAeval_of_norm_le_gen ℂ ρ _ _

/-- `affineSubst h e_n = (affineGen μ β)ⁿ`. -/
theorem affineSubst_single (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) (n : ℕ) :
    affineSubst h (lpOneAlg.single n 1) = affineGen μ β ^ n :=
  lpOneAlg.geomAeval_single ℂ ρ (affineGen μ β) 1
    (lpOneAlg.pow_le_of_norm_le ρ ((norm_affineGen μ β).trans_le h)) n

/-- The contractive bound `‖affineSubst h a‖ ≤ ‖a‖`. -/
theorem norm_affineSubst_apply_le (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ)
    (a : lpOneAlg ℕ (geomFiber ℂ ρ)) : ‖affineSubst h a‖ ≤ ‖a‖ :=
  lpOneAlg.norm_geomAeval_of_norm_le_apply_le ℂ ρ _ _ a

/-- The range of `affineSubst h` is reflection-fixed: both `refl ∘ affineSubst h` and
`affineSubst h` are continuous algebra homomorphisms agreeing on `e₁`. -/
theorem refl_affineSubst (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) (a : lpOneAlg ℕ (geomFiber ℂ ρ)) :
    lpOneAlg.refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) (affineSubst h a) = affineSubst h a := by
  have hc : (lpOneAlg.refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ)).comp (affineSubst h)
      = affineSubst h :=
    lpOneAlg.geomAlgHom_ext ρ (by rw [ContinuousAlgHom.comp_apply, affineSubst_gen, refl_affineGen])
  exact DFunLike.congr_fun hc a

/-- Evaluation of the atoms, every complex `β`:
`chebEval μ (affineSubst h e_n) s = (β (1 + s))ⁿ` for `s ∈ [-1, 1]`. -/
theorem chebEval_affineSubst_single (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) (n : ℕ) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    lpOneAlg.chebEval μ (affineSubst h (lpOneAlg.single n 1)) σ = (β * (1 + (σ : ℂ))) ^ n := by
  rw [affineSubst_single, affineGen, smul_pow, ← lpOneAlg.chebEvalAtCLM_apply μ hσ, map_smul,
    lpOneAlg.chebEvalAtCLM_apply, chebEval_affineBase_pow μ n hσ, smul_eq_mul, ← mul_pow]
  congr 1
  push_cast
  ring

/-- The generator equation: `affineSubst h (geomPrimitive ρ 1) = β • chebPrimitive μ 1`. -/
theorem affineSubst_geomPrimitive_one (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) :
    affineSubst h (lpOneAlg.geomPrimitive ρ 1) = β • lpOneAlg.chebPrimitive μ 1 := by
  rw [lpOneAlg.geomPrimitive_one, affineSubst_gen, affineGen_eq_smul,
    affineGen_one_eq_chebPrimitive_one]

/-- **The primitive identity**, division-free:
`β • (chebPrimitive μ ∘ affineSubst h) = affineSubst h ∘ geomPrimitive ρ` for every admissible
`β`, `β = 0` included. Proved by the anchored-primitive criterion from the source density and
power law, the target power law and the generator equation. -/
theorem smul_chebPrimitive_comp_affineSubst (h : ‖β‖ * (1 + (μ : ℝ)) ≤ ρ) :
    β • (lpOneAlg.chebPrimitive μ).comp (affineSubst h).toContinuousLinearMap
      = (affineSubst h).toContinuousLinearMap.comp (lpOneAlg.geomPrimitive ρ) :=
  AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq (affineSubst h) (lpOneAlg.geomPrimitive ρ)
    (lpOneAlg.chebPrimitive μ) (lpOneAlg.dense_span_geomPrimitive_one_pow ρ)
    (lpOneAlg.geomPrimitive_pow ρ) (lpOneAlg.chebPrimitive_pow μ)
    (affineSubst_geomPrimitive_one h)

end Subst

/-! ### Classification of contractive intertwiners -/

section Classification

variable {μ ρ : PosReal} [Fact (1 ≤ (μ : ℝ))]

/-- **The unit forces the generator image.** A continuous algebra homomorphism `φ` with
`chebPrimitive μ ∘ φ = λ • (φ ∘ geomPrimitive ρ)` has `λ ≠ 0` and `φ e₁ = λ⁻¹ • (T₀ + T₁)`. No
hypothesis on `λ`, no bound on `φ`. -/
theorem ne_zero_and_map_gen_eq_inv_smul_of_comp_eq_smul
    (φ : lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ)) {lam : ℂ}
    (hJ : (lpOneAlg.chebPrimitive μ).comp φ.toContinuousLinearMap
      = lam • (φ.toContinuousLinearMap.comp (lpOneAlg.geomPrimitive ρ))) :
    lam ≠ 0 ∧ φ (lpOneAlg.single 1 1) = lam⁻¹ • affineGen μ 1 := by
  have hne : lpOneAlg.chebPrimitive μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ)) ≠ 0 := fun hz => by
    have hn := norm_affineGen μ 1
    rw [affineGen_one_eq_chebPrimitive_one, hz, norm_zero, norm_one, one_mul] at hn
    have hμ : (0 : ℝ) < μ := μ.2
    linarith
  have h := AnchoredPrimitive.ne_zero_and_map_apply_one_eq_inv_smul_of_comp_eq_smul φ
    (lpOneAlg.geomPrimitive ρ) (lpOneAlg.chebPrimitive μ) hJ hne
  rwa [lpOneAlg.geomPrimitive_one, ← affineGen_one_eq_chebPrimitive_one] at h

/-- **Necessity of the admissibility inequality.** A continuous algebra homomorphism with
generator image `affineGen μ β` and `‖φ a‖ ≤ ‖a‖` for every `a` satisfies `‖β‖ (1 + μ) ≤ ρ`
(test at `e₁`). -/
theorem adm_of_contractive (φ : lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ))
    {β : ℂ} (hgen : φ (lpOneAlg.single 1 1) = affineGen μ β) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    ‖β‖ * (1 + (μ : ℝ)) ≤ ρ := by
  have h1 := hφ (lpOneAlg.single 1 1)
  rwa [hgen, norm_affineGen, lpOneAlg.norm_single, norm_one, one_mul, geomFiber_weight,
    pow_one] at h1

/-- **Classification of contractive intertwiners.** A contractive continuous algebra
homomorphism `φ` with `chebPrimitive μ ∘ φ = λ • (φ ∘ geomPrimitive ρ)` has `λ ≠ 0`, satisfies
`‖λ⁻¹‖ (1 + μ) ≤ ρ` and is `affineSubst` at `β = λ⁻¹` (uniqueness of the geometric lift). -/
theorem eq_affineSubst_of_intertwines
    (φ : lpOneAlg ℕ (geomFiber ℂ ρ) →A[ℂ] lpOneAlg ℤ (geomFiberZ ℂ μ))
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) {lam : ℂ}
    (hJ : (lpOneAlg.chebPrimitive μ).comp φ.toContinuousLinearMap
      = lam • (φ.toContinuousLinearMap.comp (lpOneAlg.geomPrimitive ρ))) :
    lam ≠ 0 ∧ ∃ h : ‖lam⁻¹‖ * (1 + (μ : ℝ)) ≤ ρ, φ = affineSubst h := by
  obtain ⟨hlam, hgen⟩ := ne_zero_and_map_gen_eq_inv_smul_of_comp_eq_smul φ hJ
  have hg : φ (lpOneAlg.single 1 1) = affineGen μ lam⁻¹ := by rw [hgen, affineGen_eq_smul μ lam⁻¹]
  exact ⟨hlam, adm_of_contractive φ hg hφ, lpOneAlg.geomAlgHom_ext ρ (by rw [hg, affineSubst_gen])⟩

end Classification

end CrossGeometry

end RadiiPolynomial

end
