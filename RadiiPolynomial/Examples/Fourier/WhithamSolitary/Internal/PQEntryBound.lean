import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.EntryBound

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

/-- Check an entry bound of `B / symbolGrid` using integer intervals scaled by
`symbolGrid` for the numerator parameter and the denominator symbol. -/
def pqEntryOK (p0 p2 D B aLo aHi hLo hHi : ℤ) : Bool :=
  let budget := B * D * min |hLo| |hHi|
  let fit := fun a : ℤ => symbolGrid * (2 * |symbolGrid * p0 + a * p2|) ≤ budget
  decide ((hHi < 0 ∨ 0 < hLo) ∧ 0 ≤ B ∧ fit aLo ∧ fit aHi)

private theorem pq_affine_abs_le {m b l u x R : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hfitl : |m * l + b| ≤ R) (hfitu : |m * u + b| ≤ R) : |m * x + b| ≤ R := by
  obtain ⟨hll, hlu⟩ := abs_le.mp hfitl
  obtain ⟨hul, huu⟩ := abs_le.mp hfitu
  rcases le_total 0 m with hp | hm
  · exact abs_le.mpr ⟨hll.trans (add_le_add (mul_le_mul_of_nonneg_left hl hp) le_rfl),
      (add_le_add (mul_le_mul_of_nonneg_left hu hp) le_rfl).trans huu⟩
  · exact abs_le.mpr ⟨hul.trans (add_le_add (mul_le_mul_of_nonpos_left hu hm) le_rfl),
      (add_le_add (mul_le_mul_of_nonpos_left hl hm) le_rfl).trans hlu⟩

theorem pqEntryOK_sound (p0 p2 D B aLo aHi hLo hHi : ℤ)
    (hcheck : pqEntryOK p0 p2 D B aLo aHi hLo hHi = true) (hD : 0 < D) {α h : ℝ}
    (haLo : (aLo : ℝ) ≤ (symbolGrid : ℝ) * α)
    (haHi : (symbolGrid : ℝ) * α ≤ (aHi : ℝ))
    (hhLo : (hLo : ℝ) ≤ (symbolGrid : ℝ) * h)
    (hhHi : (symbolGrid : ℝ) * h ≤ (hHi : ℝ)) :
    |-2 * ((p0 : ℝ) / D + α * ((p2 : ℝ) / D)) / h| ≤ (B : ℝ) / symbolGrid := by
  let G := (symbolGrid : ℝ)
  let m := min |(hLo : ℝ)| |(hHi : ℝ)|
  let budget := (B : ℝ) * (D : ℝ) * m
  let f := fun a : ℝ => G * (2 * (G * (p0 : ℝ) + a * (p2 : ℝ)))
  have hG : 0 < G := by norm_num [G, symbolGrid]
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  obtain ⟨hs, hB, hfitLo, hfitHi⟩ := of_decide_eq_true hcheck
  have hBp : 0 ≤ (B : ℝ) := by exact_mod_cast hB
  have hcast (a : ℤ)
      (ha : symbolGrid * (2 * |symbolGrid * p0 + a * p2|) ≤ B * D * min |hLo| |hHi|) :
      |f (a : ℝ)| ≤ budget := by
    rw [show |f (a : ℝ)| = G * (2 * |G * (p0 : ℝ) + (a : ℝ) * (p2 : ℝ)|) by
      simp only [f, abs_mul, abs_of_pos hG, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
    simp only [G, budget, m]
    exact_mod_cast ha
  have hAffine (a : ℝ) : f a = (G * 2 * (p2 : ℝ)) * a + G * 2 * G * (p0 : ℝ) := by
    unfold f
    ring
  have hfit : |f (G * α)| ≤ budget := by
    have hlo := hcast aLo hfitLo
    have hhi := hcast aHi hfitHi
    simp only [hAffine] at hlo hhi ⊢
    exact pq_affine_abs_le haLo haHi hlo hhi
  have hm : m ≤ |G * h| := by
    rcases hs with hs | hs
    · have hs' : (hHi : ℝ) < 0 := by exact_mod_cast hs
      exact (min_le_right _ _).trans (by
        rw [abs_of_neg hs', abs_of_neg (hhHi.trans_lt hs')]
        exact neg_le_neg hhHi)
    · have hs' : 0 < (hLo : ℝ) := by exact_mod_cast hs
      exact (min_le_left _ _).trans (by
        rw [abs_of_pos hs', abs_of_pos (hs'.trans_le hhLo)]
        exact hhLo)
  have h_ne : h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hhLo hhHi
    rcases hs with hs | hs
    · exact (not_lt_of_ge hhHi) (by exact_mod_cast hs)
    · exact (not_lt_of_ge hhLo) (by exact_mod_cast hs)
  have denom_pos : 0 < G * ((D : ℝ) * |G * h|) :=
    mul_pos hG (mul_pos hDp (abs_pos.mpr (mul_ne_zero hG.ne' h_ne)))
  have hr :
      -2 * ((p0 : ℝ) / D + α * ((p2 : ℝ) / D)) / h =
        -f (G * α) / (G * ((D : ℝ) * (G * h))) := by
    unfold f
    field_simp [hG.ne', hDp.ne', h_ne]
  have abs_denom : |G * ((D : ℝ) * (G * h))| = G * ((D : ℝ) * |G * h|) := by
    rw [abs_mul G ((D : ℝ) * (G * h)), abs_mul (D : ℝ) (G * h),
      abs_of_pos hG, abs_of_pos hDp]
  change |-2 * ((p0 : ℝ) / D + α * ((p2 : ℝ) / D)) / h| ≤ (B : ℝ) / G
  rw [hr, abs_div, abs_neg, abs_denom]
  apply (div_le_iff₀ denom_pos).mpr
  calc
    _ ≤ budget := hfit
    _ ≤ (B : ℝ) * (D : ℝ) * |G * h| :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hBp hDp.le)
    _ = _ := by
      field_simp [hG.ne']

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
