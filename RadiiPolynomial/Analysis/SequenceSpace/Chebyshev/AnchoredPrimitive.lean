import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Scalar

/-!
# The anchored Chebyshev primitive on the bilateral geometric algebra

For an `RCLike` field `𝕜` and `1 ≤ ν`, the primitive
`lpOneAlg.chebPrimitive ν : lpOneAlg ℤ (geomFiberZ 𝕜 ν) →L[𝕜] lpOneAlg ℤ (geomFiberZ 𝕜 ν)`
is the lift (`liftCLM`) of the columns
`chebPrimitiveCol ν n = s(n + 1) e_(n+1) − s(n − 1) e_(n−1) + A(n) e₀` at the constant `1 + ν`,
with `s(k) = 1/(2k)`, `s(0) = 0`, and the anchor entry `A(n) = (−1)ⁿ (s(n + 1) − s(n − 1))`.
On a symmetric element `a` (`a_(−k) = a_k`), read as `a₀ + 2 ∑_(k ≥ 1) a_k T_k`, the operator is
`∫_(−1)^x`: off mode `0` the atom law gives `(J a)_m = (a_(m−1) − a_(m+1))/(2m)`, and the
entry `A(n)` makes the signed sum
`∑_m (−1)^m (J e_n)_m` vanish (the value at `−1`).

Contents:

* namespace `RadiiPolynomial` (real column data): `chebPrimitiveCoef` (`s`), `chebPrimitiveSign`
  (`n ↦ (−1)ⁿ`), `chebPrimitiveAnchor` (`A`), `chebPrimitiveColR` (the real entry at mode `m` of
  column `n`), with `chebPrimitiveCoef_neg`, `chebPrimitiveCoef_of_ne_zero`,
  `abs_chebPrimitiveCoef_le` (`|s(k)| ≤ 1/2`), `chebPrimitiveSign_add_one`,
  `chebPrimitiveSign_sub_one`, `chebPrimitiveSign_neg`, `abs_chebPrimitiveSign`,
  `chebPrimitiveAnchor_neg`, `abs_chebPrimitiveAnchor_le` (`|A(n)| ≤ 1`),
  `chebPrimitiveColR_neg` (column `−n` is column `n` reflected). The reflection hypothesis
  `geomFiberZ_weight_neg_le` (`ω_(−m) ≤ ω_m`) that `lpOneAlg.refl` takes is in
  `Chebyshev/Scalar`.
* namespace `RadiiPolynomial.lpOneAlg`: `chebPrimitiveCol ν n` with `toRealSeq_chebPrimitiveCol`
  and the column bound `norm_chebPrimitiveCol_le` (`‖J e_n‖ ≤ (1 + ν) ν^|n|`, `1 ≤ ν`);
  `chebPrimitive ν` with its atom law `chebPrimitive_single` (`J e_n = chebPrimitiveCol ν n`);
  the unit value `chebPrimitive_one` (`J 1 = e₀ + ½ (e₁ + e₋₁)`, that is `T₀ + T₁`);
  the reflection faces `refl_chebPrimitiveCol`, `chebPrimitive_refl` (`J ∘ refl = refl ∘ J`) and
  `chebPrimitive_symm` (`J` preserves symmetric elements). On this algebra the index
  automorphism `autMap` at `AddEquiv.neg ℤ` is `refl` by the general bridge
  `lpOneAlg.autMap_neg_eq_refl` at `geomFiberZ_weight_neg_le`.

Relation to the existing real operators. `uIntegrate_CLM : l1Weighted ν →L[ℝ] l1Chebyshev ν` (`Chebyshev/UConversion`) has a
different source carrier: it reads an element of the one-index carrier `l1Weighted ν` as
`U`-coefficients and sends the atom `e_n` (`n : ℕ`) to `(n + 1)⁻¹ e_(n+1)` (`∫ U_n =
T_(n+1)/(n + 1)`), with mode `0` and the negative modes zero and no anchor. The shift-and-divide
operator `chebyshevShiftDiv_CLM = −(uIntegrate_CLM ∘ chebyshevToU_CLM)` of
`Applications/IVP/Chebyshev/Operator` acts on `l1Chebyshev ν = lpOneAlg ℤ (geomFiberZ ℝ ν)`, the
real case of this carrier, with `(c_(k+1) − c_(k−1))/(2k)` at modes `k ≥ 1` and zero at the modes
`k ≤ 0`; on the atom `e_n`, `n ≥ 1`, it gives `(2(n − 1))⁻¹ e_(n−1) − (2(n + 1))⁻¹ e_(n+1)`
(the first term absent at `n = 1`), the negative of `J e_n − A(n) e₀` at `𝕜 = ℝ`. So at modes
`k ≥ 1` the two coefficient formulas are negatives of each other; `chebPrimitive` is bilateral,
anchored at `−1`, over any `RCLike` field.

Staged: consumed by the affine Taylor-to-Chebyshev family and its primitive identity
(cross-geometry), by the complex Chebyshev evaluation (the column data), and by the operators of
the equation family and the product transport on the product carrier.
-/

noncomputable section

namespace RadiiPolynomial

/-! ### The real column data -/

/-- The primitive coefficient `s(k) = 1/(2k)`, `s(0) = 0`. -/
def chebPrimitiveCoef (k : ℤ) : ℝ := if k = 0 then 0 else 1 / (2 * k)

/-- The sign `n ↦ (−1)ⁿ` (integer power). -/
def chebPrimitiveSign (n : ℤ) : ℝ := (-1 : ℝ) ^ n

/-- The anchor entry of column `n`: `A(n) = (−1)ⁿ (s(n + 1) − s(n − 1))`. -/
def chebPrimitiveAnchor (n : ℤ) : ℝ :=
  chebPrimitiveSign n * (chebPrimitiveCoef (n + 1) - chebPrimitiveCoef (n - 1))

/-- The real entry at mode `m` of column `n`:
`s(n + 1) [m = n + 1] − s(n − 1) [m = n − 1] + A(n) [m = 0]`. -/
def chebPrimitiveColR (n m : ℤ) : ℝ :=
  (if m = n + 1 then chebPrimitiveCoef (n + 1) else 0)
    - (if m = n - 1 then chebPrimitiveCoef (n - 1) else 0)
    + (if m = 0 then chebPrimitiveAnchor n else 0)

/-- `s(−k) = −s(k)`. -/
theorem chebPrimitiveCoef_neg (k : ℤ) : chebPrimitiveCoef (-k) = -chebPrimitiveCoef k := by
  unfold chebPrimitiveCoef
  by_cases h : k = 0
  · simp [h]
  · simp only [neg_eq_zero, h, ite_false, Int.cast_neg, mul_neg, div_neg]

/-- `s(k) = 1/(2k)` for `k ≠ 0`. -/
theorem chebPrimitiveCoef_of_ne_zero {k : ℤ} (h : k ≠ 0) :
    chebPrimitiveCoef k = 1 / (2 * k) := by
  simp [chebPrimitiveCoef, h]

/-- `|s(k)| ≤ 1/2`. -/
theorem abs_chebPrimitiveCoef_le (k : ℤ) : |chebPrimitiveCoef k| ≤ 1 / 2 := by
  unfold chebPrimitiveCoef
  split_ifs with h
  · norm_num
  · have hk : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    rw [abs_div, abs_one, abs_mul, abs_two]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `(−1)^(n+1) = −(−1)ⁿ`. -/
theorem chebPrimitiveSign_add_one (n : ℤ) :
    chebPrimitiveSign (n + 1) = -chebPrimitiveSign n := by
  unfold chebPrimitiveSign
  rw [zpow_add_one₀ (by norm_num)]
  ring

/-- `(−1)^(n−1) = −(−1)ⁿ`. -/
theorem chebPrimitiveSign_sub_one (n : ℤ) :
    chebPrimitiveSign (n - 1) = -chebPrimitiveSign n := by
  unfold chebPrimitiveSign
  rw [zpow_sub_one₀ (by norm_num), inv_neg_one]
  ring

/-- `(−1)^(−n) = (−1)ⁿ`. -/
theorem chebPrimitiveSign_neg (n : ℤ) : chebPrimitiveSign (-n) = chebPrimitiveSign n := by
  unfold chebPrimitiveSign
  simp only [neg_one_zpow_eq_ite, even_neg]

/-- `|(−1)ⁿ| = 1`. -/
theorem abs_chebPrimitiveSign (n : ℤ) : |chebPrimitiveSign n| = 1 := abs_neg_one_zpow n

/-- `A(−n) = A(n)`. -/
theorem chebPrimitiveAnchor_neg (n : ℤ) : chebPrimitiveAnchor (-n) = chebPrimitiveAnchor n := by
  unfold chebPrimitiveAnchor
  rw [chebPrimitiveSign_neg, show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring,
    chebPrimitiveCoef_neg, chebPrimitiveCoef_neg]
  ring

/-- `|A(n)| ≤ 1`. -/
theorem abs_chebPrimitiveAnchor_le (n : ℤ) : |chebPrimitiveAnchor n| ≤ 1 := by
  unfold chebPrimitiveAnchor
  rw [abs_mul, abs_chebPrimitiveSign, one_mul]
  have h1 := abs_le.mp (abs_chebPrimitiveCoef_le (n + 1))
  have h2 := abs_le.mp (abs_chebPrimitiveCoef_le (n - 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Column `−n` is column `n` reflected: the entry at mode `m` of column `−n` is the entry at
mode `−m` of column `n`. -/
theorem chebPrimitiveColR_neg (n m : ℤ) : chebPrimitiveColR (-n) m = chebPrimitiveColR n (-m) := by
  unfold chebPrimitiveColR
  rw [show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring, chebPrimitiveCoef_neg,
    chebPrimitiveCoef_neg, chebPrimitiveAnchor_neg]
  split_ifs <;> first | omega | ring

namespace lpOneAlg

/-! ### The operator -/

section Col

variable {𝕜 : Type*} [RCLike 𝕜] (ν : PosReal)

/-- Column `n` of the anchored Chebyshev primitive:
`s(n + 1) e_(n+1) − s(n − 1) e_(n−1) + A(n) e₀`. -/
def chebPrimitiveCol (n : ℤ) : lpOneAlg ℤ (geomFiberZ 𝕜 ν) :=
  single (n + 1) (chebPrimitiveCoef (n + 1) : 𝕜) - single (n - 1) (chebPrimitiveCoef (n - 1) : 𝕜)
    + single 0 (chebPrimitiveAnchor n : 𝕜)

/-- The coefficients of column `n` are the real entries `chebPrimitiveColR n m`. -/
theorem toRealSeq_chebPrimitiveCol (n m : ℤ) :
    toRealSeq (chebPrimitiveCol (𝕜 := 𝕜) ν n) m = (chebPrimitiveColR n m : 𝕜) := by
  simp only [chebPrimitiveCol, chebPrimitiveColR, toRealSeq_add, toRealSeq_sub, Pi.add_apply,
    Pi.sub_apply, toRealSeq_single]
  split_ifs <;> simp

end Col

section Primitive

variable {𝕜 : Type*} [RCLike 𝕜] (ν : PosReal) [Fact (1 ≤ (ν : ℝ))]

/-- The column bound `‖J e_n‖ ≤ (1 + ν) ν^|n|` (`1 ≤ ν`). -/
theorem norm_chebPrimitiveCol_le (n : ℤ) :
    ‖chebPrimitiveCol (𝕜 := 𝕜) ν n‖
      ≤ (1 + (ν : ℝ)) * FiberTrivialization.weight (E := geomFiberZ 𝕜 ν) n := by
  have hν : (1 : ℝ) ≤ ν := Fact.out
  rw [geomFiberZ_weight, chebPrimitiveCol]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
  simp only [norm_single, geomFiberZ_weight, RCLike.norm_ofReal, Int.natAbs_zero,
    pow_zero, mul_one]
  have h1 : (ν : ℝ) ^ (n + 1).natAbs ≤ ν * ν ^ n.natAbs := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hν (by simpa using Int.natAbs_add_le n 1)
  have h2 : (ν : ℝ) ^ (n - 1).natAbs ≤ ν * ν ^ n.natAbs := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hν (by simpa using Int.natAbs_sub_le n 1)
  have h0 : (1 : ℝ) ≤ ν ^ n.natAbs := one_le_pow₀ hν
  have e1 := mul_le_mul (abs_chebPrimitiveCoef_le (n + 1)) h1 (by positivity) (by norm_num)
  have e2 := mul_le_mul (abs_chebPrimitiveCoef_le (n - 1)) h2 (by positivity) (by norm_num)
  have ha := abs_chebPrimitiveAnchor_le n
  nlinarith

/-- The reflection sends column `n` to column `−n` (`1 ≤ ν`: the algebra structure that `refl`
uses). -/
theorem refl_chebPrimitiveCol (n : ℤ) :
    refl (geomFiberZ_weight_neg_le (𝕜 := 𝕜) ν) (chebPrimitiveCol ν n)
      = chebPrimitiveCol ν (-n) :=
  ext_toRealSeq (funext fun m => by
    rw [toRealSeq_refl, toRealSeq_chebPrimitiveCol, toRealSeq_chebPrimitiveCol,
      chebPrimitiveColR_neg])

/-- **The anchored Chebyshev primitive** on `ℓ¹_(ν^|k|)(ℤ; 𝕜)`, `1 ≤ ν`: the lift of the columns
`chebPrimitiveCol ν` at the constant `1 + ν`. -/
def chebPrimitive : lpOneAlg ℤ (geomFiberZ 𝕜 ν) →L[𝕜] lpOneAlg ℤ (geomFiberZ 𝕜 ν) :=
  liftCLM (chebPrimitiveCol ν) (1 + (ν : ℝ)) (norm_chebPrimitiveCol_le ν)

/-- Atom law: `J e_n = s(n + 1) e_(n+1) − s(n − 1) e_(n−1) + A(n) e₀`. -/
theorem chebPrimitive_single (n : ℤ) :
    chebPrimitive (𝕜 := 𝕜) ν (single n 1) = chebPrimitiveCol ν n := by
  rw [chebPrimitive, liftCLM_single, one_smul]

/-- The unit value: `J 1 = e₀ + ½ (e₁ + e₋₁)` (`= T₀ + T₁`), from the column
`chebPrimitiveCol ν 0`. -/
theorem chebPrimitive_one :
    chebPrimitive (𝕜 := 𝕜) ν 1 = single 0 1 + (1 / 2 : 𝕜) • (single 1 1 + single (-1) 1) := by
  rw [one_eq_single_zero, chebPrimitive_single]
  refine ext_toRealSeq (funext fun m => ?_)
  rw [toRealSeq_chebPrimitiveCol]
  simp only [toRealSeq_add, toRealSeq_smul, Pi.add_apply, Pi.smul_apply, toRealSeq_single,
    smul_eq_mul, chebPrimitiveColR, chebPrimitiveAnchor, chebPrimitiveSign, chebPrimitiveCoef]
  split_ifs <;> first | omega | (push_cast; norm_num)

/-- `J` commutes with the reflection `a_k ↦ a_(−k)`. -/
theorem chebPrimitive_refl (a : lpOneAlg ℤ (geomFiberZ 𝕜 ν)) :
    chebPrimitive ν (refl (geomFiberZ_weight_neg_le ν) a)
      = refl (geomFiberZ_weight_neg_le ν) (chebPrimitive ν a) := by
  have h : (chebPrimitive (𝕜 := 𝕜) ν).comp
        (refl (geomFiberZ_weight_neg_le ν)).toContinuousLinearMap
      = (refl (geomFiberZ_weight_neg_le ν)).toContinuousLinearMap.comp (chebPrimitive ν) :=
    continuousLinearMap_ext fun n => by
      show chebPrimitive ν (refl (geomFiberZ_weight_neg_le ν) (single n (1 : 𝕜)))
        = refl (geomFiberZ_weight_neg_le ν) (chebPrimitive ν (single n 1))
      rw [refl_single, chebPrimitive_single, chebPrimitive_single, refl_chebPrimitiveCol]
  exact DFunLike.congr_fun h a

/-- `J` preserves symmetric elements: `refl a = a` gives `refl (J a) = J a`. -/
theorem chebPrimitive_symm {a : lpOneAlg ℤ (geomFiberZ 𝕜 ν)}
    (ha : refl (geomFiberZ_weight_neg_le ν) a = a) :
    refl (geomFiberZ_weight_neg_le ν) (chebPrimitive ν a) = chebPrimitive ν a := by
  rw [← chebPrimitive_refl, ha]

end Primitive

end lpOneAlg

end RadiiPolynomial
