import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Convolution
import RadiiPolynomial.Examples.Fourier.ConvectiveCahnHilliard.Problem
import RadiiPolynomial.Applications.Fourier.PolynomialRateSystem.Columns

/-!
# Linear symbol and compensated polynomial columns

The regularized zero mode prescribes mean zero. At every other Fourier mode the linear
symbol is `n² − n⁴/2`; the quadratic and cubic output symbols are `i D n/2` and `n²`.
One pointwise compensated-entry estimate gives both admissibility and projected norm caps
`|D|` and `2`. The bare inverse cap `2` is used for the forcing.
-/
open scoped ENNReal NNReal
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier

noncomputable section
namespace RadiiPolynomial.Examples.ConvectiveCahnHilliard

@[simp] theorem weight_one (n : ℤ) : FiberTrivialization.weight (E := E) n = 1 :=
  (WeightedScalar.fiberTrivialization_weight n).trans rfl

/-- The unit weight has convolution product constant one at exponent one. -/
theorem hrow : RowBound (FiberTrivialization.weight (E := E)) ∞ 1 :=
  RowBound.top_of_eq_one weight_one

/-- The zero mode prescribes the mean; other modes use the fourth-order symbol. -/
def μ (n : ℤ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => if n = 0 then 1 else (n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2

/-- The square and cube have output symbols `i D n / 2` and `n²`. Both symbols and the
cosine forcing vanish at mode zero, so the zero-mode equation reads `a₀ = 0`. -/
def e (D : ℝ) (n : ℤ) : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ t => (![Complex.I * (D : ℂ) * n / 2, (n : ℂ) ^ 2] : Fin 2 → ℂ) t

abbrev F : Finset ℤ := ∅
def Mh : V →L[ℂ] V := 0

private def realMu (n : ℤ) : ℝ := if n = 0 then 1 else (n : ℝ) ^ 2 - (n : ℝ) ^ 4 / 2

private theorem μ_real (n : ℤ) (i j : Fin 1) : μ n i j = (realMu n : ℂ) := by
  by_cases hn : n = 0 <;> simp [μ, realMu, hn]

/-- Three elementary denominator bounds control the inverse and both compensated columns. -/
private theorem realMu_bounds (n : ℤ) :
    (1 / 2 : ℝ) ≤ |realMu n| ∧ |(n : ℝ)| ≤ 2*|realMu n| ∧
      (n : ℝ) ^ 2 ≤ 2*|realMu n| := by
  by_cases h0 : n = 0
  · subst n; norm_num [realMu]
  by_cases h1 : n = 1
  · subst n; norm_num [realMu]
  by_cases hm1 : n = -1
  · subst n; norm_num [realMu]
  have hint : n ≤ -2 ∨ 2 ≤ n := by omega
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases hint with h | h
    · have hr : (n : ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith [sq_nonneg ((n : ℝ) + 2)]
    · have hr : (2 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hab : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rcases hint with h | h
    · have hr : (n : ℝ) ≤ -2 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    · have hr : (2 : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have h4 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sq_nonneg (n : ℝ))]
  have hm : realMu n ≤ 0 := by
    rw [realMu, ite_eq_right h0]
    nlinarith
  rw [abs_of_nonpos hm]
  unfold realMu
  rw [ite_eq_right h0]
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem realMu_ne (n : ℤ) : realMu n ≠ 0 := by
  have h := (realMu_bounds n).1
  intro hz
  rw [hz, abs_zero] at h
  norm_num at h

private theorem μ_ne (n : ℤ) : μ n 0 0 ≠ 0 := by
  rw [μ_real]
  exact_mod_cast realMu_ne n

/-- Scalar entry of the one-species matrix inverse. -/
private def inverseSymbol (n : ℤ) : ℂ := (μ n 0 0)⁻¹

/-- Auxiliary one-species inverse matrix for the determinant witness. -/
private def inverseMatrix (n : ℤ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => inverseSymbol n

private theorem μ_mul_inverse (n : ℤ) :
    μ n * inverseMatrix n = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  simpa [inverseMatrix, inverseSymbol, Matrix.one_apply] using mul_inv_cancel₀ (μ_ne n)

/-- The actual linear symbol is invertible at every Fourier mode. -/
theorem det_unit (n : ℤ) : IsUnit (μ n).det :=
  Matrix.isUnit_det_of_right_inverse (μ_mul_inverse n)

private theorem inverse_eq (n : ℤ) :
    (μ n)⁻¹ = inverseMatrix n :=
  Matrix.inv_eq_right_inv (μ_mul_inverse n)

/-- With empty head the tail symbol is the actual scalar inverse at every mode. -/
private theorem tailSymbol_eq (n : ℤ) :
    Pi.tailSymbol (F : Set ℤ) μ n = ((fun _ _ => inverseSymbol n) : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [Pi.tailSymbol_of_notMem (by simp [F]), inverse_eq]
  rfl

private theorem norm_inverse_eq (n : ℤ) : ‖inverseSymbol n‖ = |realMu n|⁻¹ := by
  rw [inverseSymbol, μ_real, norm_inv, Complex.norm_real, Real.norm_eq_abs]

private theorem ratio_bounds (n : ℤ) :
    ‖inverseSymbol n‖ ≤ 2 ∧ ‖inverseSymbol n * (n : ℂ)‖ ≤ 2 ∧
      ‖inverseSymbol n * (n : ℂ) ^ 2‖ ≤ 2 := by
  have hb := realMu_bounds n
  have hp : 0 < |realMu n| := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb.1
  constructor
  · rw [norm_inverse_eq, ← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith [hb.1]
  constructor
  · rw [norm_mul, norm_inverse_eq, Complex.norm_intCast,
      show |realMu n|⁻¹ * |(n : ℝ)| = |(n : ℝ)| / |realMu n| by ring]
    exact (div_le_iff₀ hp).2 hb.2.1
  · rw [norm_mul, norm_inverse_eq, norm_pow, Complex.norm_intCast, sq_abs,
      show |realMu n|⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / |realMu n| by ring]
    exact (div_le_iff₀ hp).2 hb.2.2

/-- The bare inverse is bounded by two, without a restriction on the convective parameter. -/
theorem hd (i j : Fin 1) :
    BddAbove (Set.range fun n => ‖Pi.tailSymbol (F : Set ℤ) μ n i j‖) := by
  refine ⟨2, Set.forall_mem_range.2 fun n => ?_⟩
  rw [tailSymbol_eq]
  exact (ratio_bounds n).1

/-- Uniform parameter-dependent caps for square and cubic rates. -/
def columnBound (D : ℝ) : Fin 2 → ℝ := ![|D|, 2]

/-- The sole model-specific compensated-symbol bound, used for admissibility and norms. -/
private theorem compensated_bound (D : ℝ) (n : ℤ) (i : Fin 1) (t : Fin 2) :
    ‖(Pi.tailSymbol (F : Set ℤ) μ n * e D n) i t‖ ≤ columnBound D t := by
  rw [Matrix.mul_apply, Fin.sum_univ_one, tailSymbol_eq]
  change ‖inverseSymbol n * e D n 0 t‖ ≤ columnBound D t
  fin_cases t
  · change ‖inverseSymbol n * (Complex.I * (D : ℂ) * n / 2)‖ ≤ |D|
    rw [show inverseSymbol n * (Complex.I * (D : ℂ) * n / 2) =
      (Complex.I * (D : ℂ) / 2) * (inverseSymbol n * n) by ring,
      norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    have h := mul_le_mul_of_nonneg_left (ratio_bounds n).2.1
      (by positivity : 0 ≤ |D|/2)
    rw [norm_mul, Complex.norm_intCast] at h
    nlinarith
  · change ‖inverseSymbol n * (n : ℂ) ^ 2‖ ≤ 2
    exact (ratio_bounds n).2.2

/-- The shared pointwise-cap producer constructs the bounded compensated columns. -/
theorem he (D : ℝ) : PolynomialRateSystem.TailBound F μ (e D) :=
  PolynomialRateSystem.tailBound_of_le F μ (e D) (fun _ t => columnBound D t) (compensated_bound D)

/-- The same model-specific pointwise bound gives the required projected operator cap. -/
theorem projected_column_le (D : ℝ) (t : Fin 2) :
    ‖(ContinuousLinearMap.proj 0 : V →L[ℂ] X) ∘L
      PolynomialRateSystem.columnAX F μ Mh (e D) (he D) t‖ ≤ columnBound D t :=
  PolynomialRateSystem.projected_columnAX_empty_le μ Mh (e D) (he D)
    (fun _ t => columnBound D t) (compensated_bound D) 0 t

/-- The existing matrix-diagonal producer bounds the bare forcing preconditioner. -/
theorem norm_AX_le : ‖PolynomialSystem.AX F μ hd Mh‖ ≤ 2 := by
  simp only [PolynomialSystem.AX, Mh, ContinuousLinearMap.zero_comp, zero_add, Pi.tailDiag]
  apply Pi.norm_diagCLM_le _ _ (C := fun _ _ => 2)
  · intro n i j
    rw [tailSymbol_eq]
    exact (ratio_bounds n).1
  · norm_num
  · intro i
    norm_num [Fin.sum_univ_one]
  · norm_num

end RadiiPolynomial.Examples.ConvectiveCahnHilliard
end
