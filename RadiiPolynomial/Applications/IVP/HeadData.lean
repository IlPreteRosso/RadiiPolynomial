import RadiiPolynomial.Operators.BlockDiagonal.WeightedL1

/-!
# Finite numerical data for coefficient IVPs

The same executable description serves one-sided Taylor coefficients and the
nonnegative part of Chebyshev storage. Array entries outside their length are
zero; the centre shape records the declared cutoff. The two matrices are
independent choices. In particular, interpreting the second matrix does not
assert that it is the Jacobian of an equation.
-/

open RadiiPolynomial

namespace IVP

structure HeadData (L N : ℕ) where
  /-- Columns of the finite return matrix. -/
  A_col : Fin L → Fin L → ℕ → Array ℚ
  /-- Columns of the matrix compared with the finite derivative. -/
  DF_col : Fin L → Fin L → ℕ → Array ℚ
  /-- Centre coordinates, with one row of length `N + 1` per component. -/
  abar_Q : Fin L → Array ℚ
  ν_q : ℚ
  habar_size : ∀ l, (abar_Q l).size = N + 1

namespace HeadData

variable {L N : ℕ}

/-- A proposed real state weight paired with its executable rational description. -/
structure AtWeight (ν : PosReal) (L N : ℕ) extends HeadData L N where
  hν : (ν : ℝ) = (ν_q : ℝ)

theorem AtWeight.ν_q_pos {ν : PosReal} (d : AtWeight ν L N) : 0 < d.ν_q := by
  have h : (0 : ℝ) < (d.ν_q : ℝ) := d.hν ▸ ν.2
  exact_mod_cast h

theorem abar_Q_getD_eq_zero (q : HeadData L N) (l : Fin L) (n : ℕ) (hn : N < n) :
    (q.abar_Q l).getD n 0 = 0 := by
  simp [Array.getD, show ¬ n < (q.abar_Q l).size by rw [q.habar_size l]; omega]

end HeadData

/-- A positive lower bound on the raw leading coefficient in all tail rows.
The resulting inverse tail is bounded and cancels the chosen comparison tail.
The raw row may grow and does not have to define a bounded endomorphism. -/
structure ReciprocalTail (N : ℕ) where
  row : ℕ → ℝ
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ n, N < n → lower ≤ row n

namespace ReciprocalTail

variable {N : ℕ} (t : ReciprocalTail N)

/-- Tail diagonal of the return. Mode zero is assigned zero and lies in the head. -/
noncomputable def inverseDiag (n : ℕ) : ℝ := if n = 0 then 0 else 1 / t.row n

theorem diagonal_eq {n : ℕ} (hn : N < n) : t.inverseDiag n = 1 / t.row n := by
  exact ite_eq_right (by omega)

theorem abs_inverseDiag_le {n : ℕ} (hn : N < n) :
    |t.inverseDiag n| ≤ 1 / t.lower := by
  have hr := t.lower_pos.trans_le (t.lower_le n hn)
  rw [t.diagonal_eq hn, abs_of_pos (div_pos one_pos hr)]
  exact one_div_le_one_div_of_le t.lower_pos (t.lower_le n hn)

theorem cancel {n : ℕ} (hn : N < n) : t.inverseDiag n * t.row n = 1 := by
  rw [t.diagonal_eq hn]
  have h : t.row n ≠ 0 := (t.lower_pos.trans_le (t.lower_le n hn)).ne'
  field_simp

end ReciprocalTail

namespace HeadData

variable {L N : ℕ} (q : HeadData L N)

/-- Interpret the executable column access convention in the real finite block. -/
noncomputable def castColumns (cols : Fin L → Fin L → ℕ → Array ℚ) : FiniteBlockMatrix L N :=
  fun l j i k => ((cols l j k.val).getD i.val 0 : ℝ)

noncomputable def approxInverse (t : ReciprocalTail N) : SystemBlockDiagData L N where
  finBlock := castColumns q.A_col
  tailDiag := fun _ n => t.inverseDiag n
  tailBound := 1 / t.lower
  tailBound_spec := fun _ _ hn => t.abs_inverseDiag_le hn

noncomputable def approxDeriv (t : ReciprocalTail N) : BlockDiagOp L N where
  finBlock := castColumns q.DF_col
  tailDiag := fun _ n => t.row n

/-- Cancellation concerns the chosen return and comparison tails. It does not
assert that the comparison is the exact derivative. -/
theorem tailCancel (t : ReciprocalTail N) (l : Fin L) (n : ℕ) (hn : N < n) :
    (q.approxInverse t).tailDiag l n * (q.approxDeriv t).tailDiag l n = 1 :=
  t.cancel hn

noncomputable def defect (t : ReciprocalTail N) : SystemBlockDiagData L N :=
  defectOfBlockDiagOp (q.approxInverse t) (q.approxDeriv t)

/-- Both IVP geometries use this scalar consequence of radii negativity to
turn the checked finite head defect into a raw-zero detector. -/
theorem defect_bound_lt_one {defect Y₀ Z₀ Z₁ r : ℝ} {Z₂ : ℝ → ℝ}
    (hr : 0 < r) (hY₀ : 0 ≤ Y₀) (hZ₀ : defect ≤ Z₀)
    (hZ₁ : 0 ≤ Z₁) (hZ₂ : 0 ≤ Z₂ r * r)
    (h : generalRadiiPolynomial Y₀ Z₀ Z₁ Z₂ r < 0) :
    defect < 1 := by
  have hZ := general_radii_poly_neg_implies_Z_lt_one hY₀ hr h
  unfold Z_bound_general at hZ
  linarith

end HeadData

end IVP
