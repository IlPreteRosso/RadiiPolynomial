import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Aeval
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Omega

/-!
# The primitive on the geometric weighted ℓ¹ algebra

For an `RCLike` field `𝕜` and `ν > 0`, the primitive
`lpOneAlg.geomPrimitive ν : lpOneAlg ℕ (geomFiber 𝕜 ν) →L[𝕜] lpOneAlg ℕ (geomFiber 𝕜 ν)` is the
lift (`liftCLM`) of the columns `geomPrimitiveCol ν n = (n + 1)⁻¹ e_(n+1)` at the constant `ν`.
On atoms it sends `e_n` to `(n + 1)⁻¹ e_(n+1)`, the coefficient form of `tⁿ ↦ ∫₀ᵗ sⁿ ds`.

Contents (namespace `RadiiPolynomial.lpOneAlg`, except the scalar inequality):

* `RadiiPolynomial.norm_natSucc_inv_le`: `‖(n + 1)⁻¹‖ ≤ 1` in an `RCLike` field.
* `geomPrimitiveCol ν n = (n + 1)⁻¹ e_(n+1)` (any normed field) and its column bound
  `norm_geomPrimitiveCol_le`: `‖(n + 1)⁻¹ e_(n+1)‖ ≤ ν νⁿ`.
* `geomPrimitive ν` with its atom law `geomPrimitive_single` (`e_n ↦ (n + 1)⁻¹ e_(n+1)`) and the
  bounds `norm_geomPrimitive_apply_le` (`‖J a‖ ≤ ν ‖a‖`) and `norm_geomPrimitive_le`
  (`‖J‖ ≤ ν`).
* The hypotheses of the sufficiency criterion
  `RadiiPolynomial.AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq` at `J = geomPrimitive ν`:
  the unit value `geomPrimitive_one` (`J 1 = e₁`), the power law `geomPrimitive_pow`
  (`J (J 1 ^ n) = (n + 1)⁻¹ • J 1 ^ (n + 1)`) and the density
  `dense_span_geomPrimitive_one_pow` of the span of the powers of `J 1` (from
  `dense_span_single`).
* `geomPrimitive_eq_shiftDivN_CLM`: at `𝕜 = ℝ` the carrier is `l1Weighted ν` (definitionally)
  and the primitive is the shift-and-divide operator `shiftDivN_CLM` of `Geometric/Omega`.

Staged: consumed by the affine Taylor-to-Chebyshev family of the cross-geometry layer (through
the criterion) and, for the bounds, by the equation-family operators on the product carrier.
-/

noncomputable section

namespace RadiiPolynomial

/-- `‖(n + 1)⁻¹‖ ≤ 1` in an `RCLike` field (`‖(n : 𝕜)‖ = n`; false in a general normed
field). -/
theorem norm_natSucc_inv_le {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : ‖((n : 𝕜) + 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← Nat.cast_succ, RCLike.norm_natCast]
  exact inv_le_one_of_one_le₀ (by norm_cast; omega)

namespace lpOneAlg

section Col

variable {𝕜 : Type*} [NormedField 𝕜] (ν : PosReal)

/-- Column `n` of the geometric primitive: `(n + 1)⁻¹ e_(n+1)`. -/
def geomPrimitiveCol (n : ℕ) : lpOneAlg ℕ (geomFiber 𝕜 ν) :=
  single (n + 1) (((n : 𝕜) + 1)⁻¹)

end Col

section Primitive

variable {𝕜 : Type*} [RCLike 𝕜] (ν : PosReal)

/-- The column bound `‖(n + 1)⁻¹ e_(n+1)‖ ≤ ν νⁿ` (`‖(n + 1)⁻¹‖ ≤ 1`). -/
theorem norm_geomPrimitiveCol_le (n : ℕ) :
    ‖geomPrimitiveCol (𝕜 := 𝕜) ν n‖
      ≤ (ν : ℝ) * FiberTrivialization.weight (E := geomFiber 𝕜 ν) n := by
  rw [geomPrimitiveCol, norm_single, geomFiber_weight, geomFiber_weight, pow_succ']
  exact mul_le_of_le_one_left (mul_pos (PosReal.coe_pos ν) (pow_pos (PosReal.coe_pos ν) n)).le
    (norm_natSucc_inv_le n)

/-- **The primitive on the geometric algebra** `ℓ¹_{νⁿ}(ℕ; 𝕜)`, every `ν > 0`: the lift of the
columns `e_n ↦ (n + 1)⁻¹ e_(n+1)` at the constant `ν`. -/
def geomPrimitive : lpOneAlg ℕ (geomFiber 𝕜 ν) →L[𝕜] lpOneAlg ℕ (geomFiber 𝕜 ν) :=
  liftCLM (geomPrimitiveCol ν) ν (norm_geomPrimitiveCol_le ν)

/-- Atom law: `J e_n = (n + 1)⁻¹ e_(n+1)`. -/
theorem geomPrimitive_single (n : ℕ) :
    geomPrimitive (𝕜 := 𝕜) ν (single n 1) = ((n : 𝕜) + 1)⁻¹ • single (n + 1) 1 := by
  rw [geomPrimitive, liftCLM_single, one_smul, geomPrimitiveCol]
  exact single_smul (E := geomFiber 𝕜 ν) (n + 1) _

/-- `‖J a‖ ≤ ν ‖a‖`. -/
theorem norm_geomPrimitive_apply_le (c : lpOneAlg ℕ (geomFiber 𝕜 ν)) :
    ‖geomPrimitive ν c‖ ≤ (ν : ℝ) * ‖c‖ :=
  norm_liftCLM_apply_le _ _ _ c

/-- `‖J‖ ≤ ν`. -/
theorem norm_geomPrimitive_le :
    ‖(geomPrimitive ν : lpOneAlg ℕ (geomFiber 𝕜 ν) →L[𝕜] lpOneAlg ℕ (geomFiber 𝕜 ν))‖
      ≤ (ν : ℝ) :=
  norm_liftCLM_le _ _ (PosReal.coe_pos ν).le

/-- Unit value: `J 1 = e₁`. -/
theorem geomPrimitive_one : geomPrimitive (𝕜 := 𝕜) ν 1 = single 1 1 := by
  rw [one_eq_single_zero, geomPrimitive_single]
  simp

/-- Power law at the unit value: `J (J 1 ^ n) = (n + 1)⁻¹ • J 1 ^ (n + 1)`, the power-law
hypothesis of `AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`. -/
theorem geomPrimitive_pow (n : ℕ) :
    geomPrimitive (𝕜 := 𝕜) ν (geomPrimitive ν 1 ^ n)
      = ((n : 𝕜) + 1)⁻¹ • geomPrimitive ν 1 ^ (n + 1) := by
  rw [geomPrimitive_one, gen_pow_eq_single, gen_pow_eq_single, geomPrimitive_single]

/-- The span of the powers of `J 1 = e₁` is dense: the density hypothesis of
`AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`. -/
theorem dense_span_geomPrimitive_one_pow :
    Dense (Submodule.span 𝕜 (Set.range fun n : ℕ => geomPrimitive (𝕜 := 𝕜) ν 1 ^ n) :
      Set (lpOneAlg ℕ (geomFiber 𝕜 ν))) := by
  have h : (fun n : ℕ => geomPrimitive (𝕜 := 𝕜) ν 1 ^ n) = fun n => single n 1 :=
    funext fun n => by rw [geomPrimitive_one, gen_pow_eq_single]
  rw [h]
  exact dense_span_single

end Primitive

/-- At real scalars the primitive is the shift-and-divide operator of `Geometric/Omega`:
`geomPrimitive ν = shiftDivN_CLM` on `l1Weighted ν = lpOneAlg ℕ (geomFiber ℝ ν)`. -/
theorem geomPrimitive_eq_shiftDivN_CLM (ν : PosReal) :
    geomPrimitive (𝕜 := ℝ) ν = shiftDivN_CLM := by
  refine continuousLinearMap_ext fun n => ?_
  rw [geomPrimitive_single, shiftDivN_CLM_apply]
  refine (l1Weighted.ext fun m => ?_).symm
  cases m with
  | zero =>
    rw [l1Weighted.toSeq_eq_toRealSeq ((_ : ℝ) • _), toRealSeq_smul, Pi.smul_apply,
      toRealSeq_single]
    simp only [Nat.zero_ne_add_one, ite_false, smul_zero]
    rfl
  | succ m =>
    rw [shiftDivN_succ_mode, l1Weighted.toSeq_eq_toRealSeq, l1Weighted.toSeq_eq_toRealSeq,
      toRealSeq_smul, Pi.smul_apply, toRealSeq_single, toRealSeq_single]
    by_cases h : m = n
    · subst h
      simp [div_eq_inv_mul]
    · simp [h]

end lpOneAlg

end RadiiPolynomial
