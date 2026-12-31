import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Integral

/-!
# Sharp net load from five Chebyshev coefficients and a tail budget

The data are synthetic. The ordinary integral annihilates mode five. Mode six has the
largest absolute integral among the remaining modes, so either sign of its coefficient
can exhaust the entire uncertainty in the load.
-/

noncomputable section

namespace RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad

/-- The five given coefficients and the unweighted ℓ¹ budget from index five onward. -/
def Admissible (a : ℕ → ℝ) : Prop :=
  a 0 = 1 / 2 ∧ a 1 = -1 / 4 ∧ a 2 = 3 / 4 ∧ a 3 = 1 / 8 ∧ a 4 = -1 / 2 ∧
  ∃ m : ℝ, HasSum (fun n : ℕ => |a (n + 5)|) m ∧ m ≤ 1 / 1000

/-- Every entry multiplies exactly one copy of the first-kind polynomial. -/
def loadDensity (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x

/-- Ordinary signed load with respect to length on the strip. -/
def load (a : ℕ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, loadDensity a x

open ChebyshevIntegral

/-- The expansion converges everywhere on the strip and can be integrated there. -/
theorem regularity {a : ℕ → ℝ} (ha : Admissible a) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun n : ℕ => a n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x)) ∧
    IntervalIntegrable (loadDensity a) MeasureTheory.volume (-1 : ℝ) 1 := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := ha
  exact converges_and_integrable (a := a) (N := 5) h

/-- The bound applies to every admissible infinite remainder. -/
theorem enclosure {a : ℕ → ℝ} (ha : Admissible a) :
    |load a - 17 / 30| ≤ 1 / 17500 := by
  obtain ⟨a0, a1, a2, a3, a4, m, h, hm⟩ := ha
  have bound := error_le (a := a) (N := 5) h
  have head : (∑ i ∈ Finset.range 5, a i * moment i) = 17 / 30 := by
    norm_num [Finset.sum_range_succ, moment, a0, a1, a2, a3, a4]
  rw [head] at bound
  exact bound.trans (by norm_num [tailConstant, firstEven]; linarith)

private def spike (c : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => -1 / 4
  | 2 => 3 / 4
  | 3 => 1 / 8
  | 4 => -1 / 2
  | 6 => c
  | _ => 0

private theorem load_spike (c : ℝ) (hc : |c| ≤ 1 / 1000) :
    Admissible (spike c) ∧ load (spike c) = 17 / 30 - c * (2 / 35) := by
  have tail : HasSum (fun n => |spike c (n + 5)|) |c| := by
    have e : (fun n => |spike c (n + 5)|) = fun n : ℕ => if n = 1 then |c| else 0 := by
      funext n
      match n with
      | 0 => exact abs_zero
      | 1 => rfl
      | k + 2 => exact abs_zero
    rw [e]
    exact hasSum_ite_eq 1 _
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, |c|, tail, hc⟩, ?_⟩
  have hz : HasSum (fun n : ℕ => |spike c (n + 7)|) 0 := by
    simp [spike]
  have e := error_le (a := spike c) (N := 7) hz
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at e
  change (∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode (spike c) x) = _
  rw [e]
  norm_num [moment, Finset.sum_range_succ, spike]
  ring

/-- Opposite signs of the sixth-degree coefficient realize the two extreme loads. -/
theorem endpoints :
    (∃ a, Admissible a ∧ load a = 17 / 30 - 1 / 17500) ∧
    (∃ a, Admissible a ∧ load a = 17 / 30 + 1 / 17500) := by
  constructor
  · refine ⟨_, (load_spike (1 / 1000) (by norm_num)).1, ?_⟩
    rw [(load_spike (1 / 1000) (by norm_num)).2]
    norm_num
  · refine ⟨_, (load_spike (-1 / 1000) (by norm_num)).1, ?_⟩
    rw [(load_spike (-1 / 1000) (by norm_num)).2]
    norm_num

/-- The enclosure has width below the requested tolerance and no narrower interval works. -/
theorem optimal_width :
    (17 / 30 + 1 / 17500 : ℝ) - (17 / 30 - 1 / 17500) = 1 / 8750 ∧
    (1 / 8750 : ℝ) ≤ 1 / 5000 ∧
    ∀ lo hi : ℝ, (∀ a, Admissible a → load a ∈ Set.Icc lo hi) → 1 / 8750 ≤ hi - lo := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro lo hi hall
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := endpoints
  linarith [(hall a ha).1, (hall b hb).2]

end RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad
