import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellCalculus
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def cosineCoeff (d : ℝ) (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  (2*d)⁻¹ * ∫ x in Ioo (-d) d, cellCos d k x * f x

def tableEntry {N : ℕ} (W : Fin (N+1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < N+1 then W ⟨k,h⟩ else 0

theorem cellCos_natAbs (d : ℝ) (k : ℤ) (x : ℝ) :
    cellCos d k x = cellCos d (k.natAbs : ℤ) x := by
  have h : k = (k.natAbs : ℤ) ∨ k = -(k.natAbs : ℤ) := by omega
  rcases h with h|h
  · exact congrArg (fun n => cellCos d n x) h
  · conv_lhs => rw [h]
    simp [cellCos, cellFrequency, neg_mul, neg_div]

private theorem continuous_cellCos (d : ℝ) (k : ℤ) : Continuous (cellCos d k) := by
  unfold cellCos
  fun_prop

private theorem continuous_cosineTable {N : ℕ} (d : ℝ) (W : Fin (N+1) → ℝ) :
    Continuous (cosineTable d W) := by
  unfold cosineTable
  fun_prop

theorem cosineCoeff_table {d : ℝ} (hd : 0 < d) {N : ℕ} (W : Fin (N+1) → ℝ) (k : ℤ) :
    cosineCoeff d (cosineTable d W) k = tableEntry W k.natAbs := by
  let a : ℕ := k.natAbs
  let M : Fin (N+1) → ℝ := fun i => (if i.val = 0 then 1 else 2) * W i
  have he (x : ℝ) : cellCos d k x * cosineTable d W x =
      ∑ i, M i * (cellCos d a x * cellCos d i.val x) := by
    unfold cosineTable
    rw [cellCos_natAbs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change cellCos d a x * (M i * cellCos d i.val x) = _
    ring
  have hI (i : Fin (N+1)) :
      IntegrableOn (fun x => M i * (cellCos d a x * cellCos d i.val x))
        (Ioo (-d) d) volume :=
    (((continuous_cellCos d a).mul (continuous_cellCos d i.val)).const_mul (M i)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  unfold cosineCoeff
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  simp_rw [integral_const_mul, integral_cellCos_product hd]
  by_cases ha : a < N+1
  · let j : Fin (N+1) := ⟨a,ha⟩
    rw [Finset.sum_eq_single j]
    · have hA : a = j.val := rfl
      rw [ite_eq_left hA]
      change (2*d)⁻¹ * ((if a = 0 then 1 else 2) * W j * (if a = 0 then 2*d else d)) =
        tableEntry W a
      rw [tableEntry, dite_eq_left ha]
      split_ifs <;> field_simp <;> rfl
    · intro i _ hij
      rw [ite_eq_right (show a ≠ i.val from fun h => hij (Fin.ext h.symm)), mul_zero]
    · simp
  · rw [tableEntry, dite_eq_right ha]
    have hsum : (∑ i : Fin (N+1), M i * (if a = i.val then (if a = 0 then 2*d else d) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right (show a ≠ i.val from fun h => ha (h ▸ i.isLt)), mul_zero]
    rw [hsum, mul_zero]

/-- Multiplication by one unscaled cosine has the signed half-sum readback.
The sign and absolute-mode convention are retained on both summands. -/
theorem cosineCoeff_cos_mul {d : ℝ} (hd : 0 < d) {N : ℕ}
    (W : Fin (N+1) → ℝ) (i j : ℤ) :
    cosineCoeff d (fun x => cellCos d j x * cosineTable d W x) i =
      (tableEntry W (i+j).natAbs + tableEntry W (i-j).natAbs)/2 := by
  have he (x : ℝ) : cellCos d i x * (cellCos d j x * cosineTable d W x) =
      ((cellCos d (i+j) x * cosineTable d W x) +
        (cellCos d (i-j) x * cosineTable d W x)) / 2 := by
    rw [← mul_assoc, cellCos_product]
    ring
  have hI (k : ℤ) : IntegrableOn (fun x => cellCos d k x * cosineTable d W x)
      (Ioo (-d) d) volume :=
    ((continuous_cellCos d k).mul (continuous_cosineTable d W)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  calc
    _ = (cosineCoeff d (cosineTable d W) (i+j) + cosineCoeff d (cosineTable d W) (i-j))/2 := by
      unfold cosineCoeff
      simp_rw [he, integral_div, integral_add (hI _) (hI _)]
      ring
    _ = _ := by rw [cosineCoeff_table hd, cosineCoeff_table hd]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
