import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedY
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.OperatorBounds

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

def ofRationalTable (s : Finset Grid) (q : Grid → ℚ) : Family :=
  ∑ n ∈ s, single n ((q n : ℝ) : ℂ)

theorem ofRationalTable_coeff (s : Finset Grid) (q : Grid → ℚ) (n : Grid) :
    toRealSeq (ofRationalTable s q) n = if n ∈ s then ((q n : ℝ) : ℂ) else 0 := by
  rw [ofRationalTable, toRealSeq_finset_sum]
  simp only [toRealSeq_single]
  simp

theorem ofRationalTable_norm (s : Finset Grid) (q : Grid → ℚ) :
    ‖ofRationalTable s q‖ = ((∑ n ∈ s, |q n| : ℚ) : ℝ) := by
  rw [norm_eq_tsum, tsum_eq_sum (s := s) (fun n hn => by
      rw [norm_eq_abs_toReal_mul_weight, ofRationalTable_coeff,
        ite_eq_right hn, norm_zero, zero_mul]), Rat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [norm_eq_abs_toReal_mul_weight, ofRationalTable_coeff, ite_eq_left hn,
    WeightedScalar.fiberTrivialization_weight, unitWeight,
    mul_one, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]

theorem fixedDiv_norm (s : Finset Grid) (z : Grid → ℤ) {d : ℤ} (hd : 0 < d) :
    ‖ofRationalTable s (fun n => (z n : ℚ)/d)‖ = (((∑ n ∈ s, |z n| : ℤ) : ℚ)/d : ℚ) := by
  rw [ofRationalTable_norm]
  have hq : (0 : ℚ) < d := by exact_mod_cast hd
  simp only [abs_div, abs_of_pos hq, ← Finset.sum_div, Int.cast_sum, Int.cast_abs]

theorem fixedDiv_norm_le (s : Finset Grid) (z : Grid → ℤ) {d : ℤ} {r : ℚ}
    (hd : 0 < d) (h : (((∑ n ∈ s, |z n| : ℤ) : ℚ)/d) ≤ r) :
    ‖ofRationalTable s (fun n => (z n : ℚ)/d)‖ ≤ (r : ℝ) := by
  rw [fixedDiv_norm s z hd]
  exact Rat.cast_le.mpr h

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
