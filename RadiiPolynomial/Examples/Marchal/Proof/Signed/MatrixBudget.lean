import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadSum

/-! Inverse shards, row-weight bounds and entrywise rounding error. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma

def sourceGroups : Array (ℕ × ℕ × Array (ℤ × ℤ)) :=
  #[(0,32,inverseInput0),(32,32,inverseInput1),(64,32,inverseInput2),(96,32,inverseInput3),
    (128,32,inverseInput4),(160,32,inverseInput5),(192,32,inverseInput6),(224,32,inverseInput7),
    (256,30,inverseInput8)]

theorem sourceHeadWeights : ∀ i : Fin activeRows,
    headWeightDenom ≤ headWeightNum i.val ∧
    headWeightNum i.val ≤ 1600 * headWeightDenom := by
  native_decide

theorem oneEntryRoundBudget (q : ℚ) :
    |q - ((⌊q*(scale:ℚ)+1/2⌋ : ℤ) : ℚ)/(scale:ℚ)| ≤ 1/(2*(scale:ℚ)) := by
  have hp : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
  let t := q*(scale:ℚ)+1/2
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have h : |q*(scale:ℚ) - (⌊t⌋:ℚ)| ≤ (1/2:ℚ) := by
    rw [abs_le]
    dsimp [t] at h₁ h₂
    constructor <;> linarith
  change |q- (⌊t⌋:ℚ)/(scale:ℚ)| ≤ _
  calc
    _ = |(q*(scale:ℚ)-(⌊t⌋:ℚ))/(scale:ℚ)| := by congr 1; field_simp [hp.ne']
    _ = |q*(scale:ℚ)-(⌊t⌋:ℚ)|/(scale:ℚ) := by rw [abs_div,abs_of_pos hp]
    _ ≤ (1/2:ℚ)/(scale:ℚ) := div_le_div_of_nonneg_right h hp.le
    _ = _ := by rw [div_div]

end RadiiPolynomial.Examples.Marchal.Internal.Residual
