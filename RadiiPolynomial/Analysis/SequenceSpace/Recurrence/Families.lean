import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Splitting
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Product
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Ultraspherical

/-!
# The same geometric construction for powers and normalized ultraspherical modes

A product need not admit bounded division. The two criteria below keep the
normalization and radius visible.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

variable {w : ℕ → ℝ} [PosWeight w] {ν : ℝ}

/-- A geometric weight with base at least one meets the two weight conditions
of the product construction. The limit of c is only needed for sharp division. -/
theorem geometric_product (c : ℕ → ℝ) (h0 : c 0 = 0) (mono : Monotone c)
    (hh : ∀ n, c n ≤ 1/2) (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n) :
    ∃ B : Space w →L[ℝ] Space w →L[ℝ] Space w, IsProduct c B ∧
      (∀ x y, B x y = B y x) ∧ ‖B‖ ≤ 1 := by
  have wm : Monotone w := by
    intro m n h
    rw [hw, hw]
    exact pow_le_pow_right₀ hv h
  have sub (m n : ℕ) : w (m+n) ≤ w m * w n := by rw [hw, hw, hw, pow_add]
  obtain ⟨B, hB, _, comm, hprice, _⟩ := exists_product c h0 mono hh wm sub
  exact ⟨B, hB, comm, hprice⟩

variable {B : Space w →L[ℝ] Space w →L[ℝ] Space w} {K : ℝ}

/-- The optimal bound for division in the Taylor model is 1/ν. -/
theorem IsProduct.taylor_division_iff (hB : IsProduct (fun _ => 0) B)
    (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n) (hk : 0 ≤ K) :
    HasBoundedDivision B K ↔ 1 ≤ ν * K := by
  simpa only [sub_zero, one_mul, zero_div] using
    hB.hasBoundedDivision_iff rfl monotone_const (fun _ => by norm_num)
      (b := 0) tendsto_const_nhds hv hw hk

/-- Every nonnegative ultraspherical order gives the same optimal bound.
For ν = 1 no finite K pays for the series component. -/
theorem IsProduct.ultraspherical_division_iff {d : ℝ} (hB : IsProduct (ultraspherical d) B)
    (hd : 0 ≤ d) (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n) (hk : 0 ≤ K) :
    HasBoundedDivision B K ↔ 1 ≤ (ν-1/ν)/2 * K := by
  rw [hB.hasBoundedDivision_iff (ultraspherical_zero d)
    (ultraspherical_monotone hd) (ultraspherical_le_half hd)
    (tendsto_ultraspherical d) hv hw hk]
  rw [show (1-1/2)*ν - (1/2)/ν = (ν-1/ν)/2 by ring]

end RadiiPolynomial.Recurrence
