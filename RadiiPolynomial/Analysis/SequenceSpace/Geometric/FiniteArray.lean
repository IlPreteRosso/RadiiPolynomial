import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Evaluation

/-! Finite coefficient arrays in the real geometric weighted algebra, in increasing
degree order with zero padding. The same interpretation supplies both the weighted
sequence readback and the finite polynomial on the real line. -/

noncomputable section

namespace RadiiPolynomial.l1Weighted

variable {ν : PosReal}

/-- Interpret a real coefficient array, with its first entry in degree zero. -/
def ofArray (coeffs : Array ℝ) : l1Weighted ν :=
  mk (fun n => coeffs.getD n 0) (by
    rw [mem_iff]
    apply summable_of_ne_finset_zero (s := Finset.range coeffs.size)
    intro n hn
    have h : coeffs.size ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h])

@[simp]
theorem toSeq_ofArray (coeffs : Array ℝ) (n : ℕ) :
    toSeq (ofArray coeffs : l1Weighted ν) n = coeffs.getD n 0 := rfl

theorem toSeq_ofArray_eq_zero (coeffs : Array ℝ) {n : ℕ} (hn : coeffs.size ≤ n) :
    toSeq (ofArray coeffs : l1Weighted ν) n = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn]

/-- A finite array evaluates as its polynomial for every real argument. -/
theorem eval_ofArray (coeffs : Array ℝ) (t : ℝ) :
    eval (ofArray coeffs : l1Weighted ν) t =
      ∑ n ∈ Finset.range coeffs.size, coeffs.getD n 0 * t ^ n := by
  unfold eval
  rw [tsum_eq_sum (s := Finset.range coeffs.size) (fun n hn => by
    rw [toSeq_ofArray_eq_zero coeffs (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))),
      zero_mul])]
  simp only [toSeq_ofArray]

/-- Interpret exact rational coefficients in the real weighted algebra. -/
def ofRatArray (coeffs : Array ℚ) : l1Weighted ν :=
  ofArray (coeffs.map (fun q : ℚ => (q : ℝ)))

@[simp]
theorem toSeq_ofRatArray (coeffs : Array ℚ) (n : ℕ) :
    toSeq (ofRatArray coeffs : l1Weighted ν) n = (coeffs.getD n 0 : ℝ) := by
  rw [ofRatArray, toSeq_ofArray]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases coeffs[n]? <;> simp

theorem toSeq_ofRatArray_eq_zero (coeffs : Array ℚ) {n : ℕ} (hn : coeffs.size ≤ n) :
    toSeq (ofRatArray coeffs : l1Weighted ν) n = 0 := by
  simpa only [ofRatArray] using
    (toSeq_ofArray_eq_zero (ν := ν) (coeffs.map (fun q : ℚ => (q : ℝ)))
      (by simpa only [Array.size_map] using hn))

/-- Exact finite polynomial at any real argument, including outside the
admissible interval for arbitrary infinite series. -/
theorem eval_ofRatArray (coeffs : Array ℚ) (t : ℝ) :
    eval (ofRatArray coeffs : l1Weighted ν) t =
      ∑ n ∈ Finset.range coeffs.size, (coeffs.getD n 0 : ℝ) * t ^ n := by
  rw [ofRatArray, eval_ofArray, Array.size_map]
  exact Finset.sum_congr rfl fun n _ =>
    congrArg (fun a : ℝ => a * t ^ n) (toSeq_ofRatArray (ν := ν) coeffs n)

end RadiiPolynomial.l1Weighted
