import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.WeightedIntegral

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

private theorem known_load {a : ℕ → ℝ} (a0 : a 0 = 1/2) (a2 : a 2 = 3/4)
    (a4 : a 4 = -1/2) :
    (∑ i ∈ Finset.range 5, a i * moment i) = 17 / 30 := by
  norm_num [Finset.sum_range_succ, moment, a0, a2, a4]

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
  obtain ⟨a0, _, a2, _, a4, m, h, hm⟩ := ha
  have bound := error_le (a := a) (N := 5) h
  rw [known_load a0 a2 a4] at bound
  exact bound.trans (by norm_num [tailConstant, firstEven]; linarith)

private def spike (c : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => -1 / 4
  | 2 => 3 / 4
  | 3 => 1 / 8
  | 4 => -1 / 2
  | 6 => c
  | _ => 0

private theorem spike_tail (c : ℝ) (w : ℕ → ℝ) :
    HasSum (fun n => |spike c (n + 5)| * w (n + 5)) (|c| * w 6) := by
  have e : (fun n => |spike c (n + 5)| * w (n + 5)) =
      fun n : ℕ => if n = 1 then |c| * w 6 else 0 := by
    funext n
    match n with
    | 0 => simp [spike]
    | 1 => rfl
    | k + 2 => simp [spike]
  rw [e]
  exact hasSum_ite_eq 1 _

private theorem load_spike (c : ℝ) (hc : |c| ≤ 1 / 1000) :
    Admissible (spike c) ∧ load (spike c) = 17 / 30 - c * (2 / 35) := by
  have tail : HasSum (fun n => |spike c (n + 5)|) |c| := by
    simpa only [mul_one] using spike_tail c (fun _ => 1)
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

/-! ## The same head with a weighted tail budget

Both bounds below start from this stronger datum. Dropping the weights before
using cancellation loses a factor of two. The old unweighted question above
has a different uncertainty set.
-/

/-- The omitted coefficients now cost 2ⁿ per unit, using their absolute indices. -/
def WeightedAdmissible (a : ℕ → ℝ) : Prop :=
  a 0 = 1 / 2 ∧ a 1 = -1 / 4 ∧ a 2 = 3 / 4 ∧ a 3 = 1 / 8 ∧ a 4 = -1 / 2 ∧
  ∃ m : ℝ, HasSum (fun n : ℕ => |a (n + 5)| * (2 : ℝ)^(n + 5)) m ∧ m ≤ 1 / 1000

/-- Compare with first dropping the weight using only the first omitted index, five. -/
theorem unweighted_relaxation {a : ℕ → ℝ} (ha : WeightedAdmissible a) :
    |load a - 17 / 30| ≤ 1 / 560000 := by
  obtain ⟨a0, _, a2, _, a4, m, hs, hm⟩ := ha
  have point (n : ℕ) : |a (n + 5)| ≤ |a (n + 5)| * (2 : ℝ)^(n + 5) / 32 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
    exact mul_le_mul_of_nonneg_left
      (show (32:ℝ) ≤ 2^(n+5) from (show (32:ℝ) = 2^5 by norm_num).le.trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 5 n))) (abs_nonneg _)
  have h := hs.div_const 32
  have s := h.summable.of_nonneg_of_le (fun n => abs_nonneg _) point
  have budget := s.tsum_le_tsum point h.summable
  rw [h.tsum_eq] at budget
  have e := error_le (a := a) (N := 5) s.hasSum
  rw [known_load a0 a2 a4] at e
  exact e.trans (by norm_num [tailConstant, firstEven]; linarith)

/-- Price each omitted moment before taking the maximum. Index six is decisive. -/
theorem weighted_enclosure {a : ℕ → ℝ} (ha : WeightedAdmissible a) :
    |load a - 17 / 30| ≤ 1 / 1120000 := by
  obtain ⟨a0, _, a2, _, a4, m, h, hm⟩ := ha
  have e := weighted_error_le (w := fun i => (2:ℝ)^i) (fun _ => one_le_pow₀ (by norm_num))
    (fun _ _ le => pow_le_pow_right₀ (by norm_num) le) (a := a) (N := 5) h
  rw [known_load a0 a2 a4] at e
  exact e.trans (by norm_num [tailConstant, firstEven]; linarith)

private theorem weighted_spike (c : ℝ) (hc : |c| = 1 / 64000) :
    WeightedAdmissible (spike c) ∧ load (spike c) = 17 / 30 - c * (2 / 35) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, |c| * 2^6, ?_, by rw [hc]; norm_num⟩,
    (load_spike c (by linarith)).2⟩
  exact spike_tail c (fun i => (2:ℝ)^i)

/-- The smaller radius is sharp even with all five head entries prescribed. -/
theorem weighted_endpoints :
    (∃ a, WeightedAdmissible a ∧ load a = 17 / 30 - 1 / 1120000) ∧
    (∃ a, WeightedAdmissible a ∧ load a = 17 / 30 + 1 / 1120000) := by
  constructor
  · obtain ⟨h, e⟩ := weighted_spike (1/64000) (by norm_num)
    exact ⟨_, h, by rw [e]; norm_num⟩
  · obtain ⟨h, e⟩ := weighted_spike (-1/64000) (by norm_num)
    exact ⟨_, h, by rw [e]; norm_num⟩

end RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad
