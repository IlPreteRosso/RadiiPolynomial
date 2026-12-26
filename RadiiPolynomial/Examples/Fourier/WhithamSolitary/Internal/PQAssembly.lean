import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQLocality
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQRowSoundness

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open scoped BigOperators

def pqCapNumerator : WaveCase → ℕ
  | .gravityCase => 1029
  | .capillaryCase => 277

noncomputable def pqCertifiedCap (w : WaveCase) : ℝ := (pqCapNumerator w : ℝ) / 10000

def pqBudgetTotal (w : WaveCase) : ℕ :=
  ((List.range (w.data.order+1)).map fun i => (pqRowBudgets w)[i]!).sum

/-- Compare the total budget with the squared cap using integer arithmetic. -/
def pqBudgetCheck (w : WaveCase) : Bool :=
  decide ((pqBudgetTotal w : ℤ) * 10000^2 ≤ (pqCapNumerator w : ℤ)^2 * pqMassScale)

private theorem pqBudgetTotal_eq_sum (w : WaveCase) :
    pqBudgetTotal w = ∑ i : Fin (w.data.order+1), (pqRowBudgets w)[i.val]! := by
  unfold pqBudgetTotal
  have h : ((List.range (w.data.order+1)).map fun i => (pqRowBudgets w)[i]!) =
      List.ofFn (fun i : Fin (w.data.order+1) => (pqRowBudgets w)[i.val]!) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [h, List.sum_ofFn]

theorem pqBudgetCheck_sound (w : WaveCase) (h : pqBudgetCheck w = true) :
    (∑ i : Fin (w.data.order+1), ((pqRowBudgets w)[i.val]! : ℝ)/(pqMassScale : ℝ)) ≤
      (pqCertifiedCap w)^2 := by
  have hDef : pqBudgetCheck = fun w => decide
      ((pqBudgetTotal w : ℤ) * 10000^2 ≤ (pqCapNumerator w : ℤ)^2 * pqMassScale) := rfl
  have hInt : (pqBudgetTotal w : ℤ) * 10000^2 ≤ (pqCapNumerator w : ℤ)^2 * pqMassScale :=
    of_decide_eq_true ((congrFun hDef w).symm.trans h)
  have hReal : (pqBudgetTotal w : ℝ) * 10000^2 ≤
      (pqCapNumerator w : ℝ)^2 * (pqMassScale : ℝ) := by exact_mod_cast hInt
  have hs : (0 : ℝ) < (pqMassScale : ℝ) := by norm_num [pqMassScale]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← pqBudgetTotal_eq_sum, pqCertifiedCap, div_pow]
  exact (div_le_div_iff₀ hs (by positivity)).mpr hReal

theorem pqMassSq_from_checked_rows (w : WaveCase)
    (hall : ∀ i : Fin (w.data.order+1),
      pqRowCheck (prepared w) (symbolTail w) (pqRowBudgets w) i.val = true)
    (hbudget : pqBudgetCheck w = true) : pqMassSq w ≤ (pqCertifiedCap w)^2 := by
  calc
    pqMassSq w ≤ ∑ i : Fin (w.data.order+1), ((pqRowBudgets w)[i.val]! : ℝ)/(pqMassScale : ℝ) := by
      unfold pqMassSq
      exact Finset.sum_le_sum (fun i _ => pqRowCheck_sound w i (hall i))
    _ ≤ _ := pqBudgetCheck_sound w hbudget

theorem actual_pq_budget_check (w : WaveCase) : pqBudgetCheck w = true := by
  cases w <;> native_decide

theorem pqMassSq_from_rows (w : WaveCase)
    (hall : ∀ i : Fin (w.data.order+1),
      pqRowCheck (prepared w) (symbolTail w) (pqRowBudgets w) i.val = true) :
    pqMassSq w ≤ (pqCertifiedCap w)^2 :=
  pqMassSq_from_checked_rows w hall (actual_pq_budget_check w)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
