import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Balance

/-!
# Positivity from monotonicity on each parity class

Following Szwarc (1992), Part II, Theorem 1, p. 966, sum the weighted recurrence
over every other index. Exchange moves an even index into the output position.
Continuity of each finite column entry then admits vanishing backward steps.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Linearization

private theorem zero_wrong_parity (c : ℕ → ℝ) (h0 : c 0 = 0) (hlt : ∀ i, c i < 1)
    (i j k : ℕ) (hne : (i+j)%2 ≠ k%2) : mirror c (delta k) i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases i with
    | zero =>
      rw [mirror_symm]
      simp [mirror, extend, delta, show k ≠ j by omega]
    | succ i =>
      have h := mirror_rows c (delta k) (fun l => (sub_pos.mpr (hlt l)).ne') i j
      unfold row at h
      have hl : c i * mirror c (delta k) (i-1) j = 0 := by
        by_cases hi : i = 0
        · rw [hi, h0, zero_mul]
        rw [ih _ (by omega) _ (by omega), mul_zero]
      have hr : c j * mirror c (delta k) i (j-1) = 0 := by
        by_cases hj : j = 0
        · rw [hj, h0, zero_mul]
        rw [ih _ (by omega) _ (by omega), mul_zero]
      rw [hl, hr, ih i (by omega) (j+1) (by omega), mul_zero, zero_add, add_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr (hlt i)).ne'

open Finset

private def window (u : Grid) (a j r : ℕ) : ℝ := ∑ l ∈ range r, u (a+2*l) j

private theorem window_shift (u : Grid) (a j r : ℕ) :
    window u (a+2) j r + u a j = window u a j (r+1) := by
  unfold window
  rw [sum_range_succ']
  simp only [mul_zero, add_zero]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [show a+2+2*l = a+2*(l+1) by omega]

private theorem cross (c : ℕ → ℝ) (u : Grid) (a j r : ℕ) :
    (∑ l ∈ range (r+1), (c (a+2*l+2) * u (a+2*l+2) j +
      (1-c (a+2*l)) * u (a+2*l) j)) =
    window u a j (r+2) - (1-c (a+2*(r+1))) * u (a+2*(r+1)) j - c a * u a j := by
  induction r with
  | zero => simp [window, sum_range_succ]; ring
  | succ r ih =>
    rw [sum_range_succ, ih, show a+2*(r+1)+2 = a+2*(r+1+1) by omega]
    unfold window
    rw [sum_range_succ _ (r+2)]
    ring

private def eqflux (c : ℕ → ℝ) (u : Grid) (a j : ℕ) : Prop :=
  c (j+1) * u (a+1) (j+1) + (if j=0 then (0:ℝ) else 1-c (j-1))*u (a+1) (j-1) =
    c (a+2)*u (a+2) j + (1-c a)*u a j

private theorem flux_sum (c : ℕ → ℝ) (u : Grid) (a j r : ℕ)
    (hr : ∀ l, eqflux c u (a+2*l) j) :
    c (j+1) * window u (a+1) (j+1) (r+1) + (if j=0 then (0:ℝ) else 1-c (j-1))*window u (a+1) (j-1) (r+1) =
    window u a j (r+2) - (1-c (a+2*(r+1))) * u (a+2*(r+1)) j - c a * u a j := by
  rw [← cross]
  unfold window
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [show a+1+2*l = a+2*l+1 by omega]
  exact hr l

-- Sum the recurrence on a parity class to control the two boundary terms.
private theorem triangle (c : ℕ → ℝ) (h0 : c 0 = 0) (hh : ∀ i, c i ≤ 1/2)
    (hp : ∀ i, 0 < c (i+1)) (mono : ∀ i, c i ≤ c (i+2))
    (u : Grid) (init : ∀ i, 0 ≤ u i 0)
    (rows : ∀ a j, eqflux c u a j) (t : ℕ) :
    ∀ j, 0 ≤ u (2*t+j) j := by
  have H (j : ℕ) : ∀ t, 0 ≤ u (2*t+j) j ∧ ∀ r,
      (if j=0 then (0:ℝ) else 1-c (j-1)) * window u (2*t+j+1) (j-1) (r+1) ≤
      c j * window u (2*t+j) j (r+2) := by
    clear t
    induction j with
    | zero =>
      intro t
      refine ⟨init _, ?_⟩
      intro r
      simp [h0]
    | succ j ih =>
      intro t
      have step (r : ℕ) :
          (1-c j)*window u (2*t+j+2) j r ≤ c (j+1)*window u (2*t+j+1) (j+1) (r+1) := by
        have hs := flux_sum c u (2*t+j) j r (fun _ => rows _ _)
        have hl := (ih t).1
        have hr : 0 ≤ u (2*t+j+2*(r+1)) j := by
          rw [show 2*t+j+2*(r+1) = 2*(t+r+1)+j by omega]
          exact (ih _).1
        have hm (k : ℕ) : c j ≤ c (2*k+j) := by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [show 2*(k+1)+j = 2*k+j+2 by omega]
            exact ihk.trans (mono _)
        have hl' := mul_le_mul_of_nonneg_right (show c (2*t+j) ≤ 1-c j by
          linarith [hh (2*t+j), hh j]) hl
        have hr' := mul_le_mul_of_nonneg_right (show 1-c (2*t+j+2*(r+1)) ≤ 1-c j by
          rw [show 2*t+j+2*(r+1) = 2*(t+r+1)+j by omega]
          exact sub_le_sub_left (hm _) _) hr
        have hw := window_shift u (2*t+j) j r
        have he : window u (2*t+j) j (r+2) =
            window u (2*t+j) j (r+1) + u (2*t+j+2*(r+1)) j := sum_range_succ _ _
        have hf := congrArg (fun x => (1-c j)*x) (show window u (2*t+j+2) j r + u (2*t+j) j + u (2*t+j+2*(r+1)) j = window u (2*t+j) j (r+2) by rw [hw, he])
        linarith only [hs, (ih t).2 r, hl', hr', hf]
      constructor
      · have h := step 0
        simp [window] at h
        exact nonneg_of_mul_nonneg_right h (hp j)
      · intro r
        simpa [Nat.add_assoc] using step (r+1)
  exact fun j => (H j t).1

private def weighted (c : ℕ → ℝ) (k i j : ℕ) : ℝ :=
  mirror c (delta k) i j / (d c i * d c j)

section

variable (c : ℕ → ℝ) (h0 : c 0 = 0) (hh : ∀ i, c i ≤ 1/2)
    (hp : ∀ i, 0 < c (i+1)) (mono : ∀ i, c i ≤ c (i+2))

include h0 hh hp in
private theorem weighted_rows (k a j : ℕ) : eqflux c (weighted c k) a j := by
  have lt (i : ℕ) : c i < 1 := by linarith [hh i]
  have dp := d_pos c lt hp
  have hd (i : ℕ) := (dp i).ne'
  have step (i : ℕ) : c (i+1) / d c (i+1) = (1-c i) / d c i := by
    rw [div_eq_div_iff (hd _) (hd _)]
    exact (balance c (fun n => (sub_pos.mpr (lt n)).ne') i).symm
  have back (i : ℕ) : (if i=0 then (0:ℝ) else 1-c (i-1)) / d c (i-1) = c i / d c i := by
    cases i with
    | zero => simp [h0]
    | succ i => simpa using (step i).symm
  have hr := sub_eq_zero.mp (mirror_rows c (delta k) (fun i => (sub_pos.mpr (lt i)).ne') (a+1) j)
  unfold eqflux weighted
  simp only [← div_div]
  have sm (x y z w : ℝ) : x * (y / z / w) = x / w * y / z := by ring
  have sn (x y z w : ℝ) : x * (y / z / w) = x / z * y / w := by ring
  calc
    _ = ((1-c j)*mirror c (delta k) (a+1) (j+1) + c j * mirror c (delta k) (a+1) (j-1))
        / d c (a+1) / d c j := by
      rw [sm, sm, step, back]
      ring
    _ = _ := by
      rw [← hr, sn (c (a+2)), sn (1-c a), step (a+1), ← step a, Nat.add_sub_cancel]
      ring

include h0 hh hp mono in
private theorem parity_triangle (i j k : ℕ) : 0 ≤ mirror c (delta k) i j := by
  have lt (i : ℕ) : c i < 1 := by linarith [hh i]
  have evenK (l : ℕ) (hl : l%2 = 0) (a b : ℕ) (hab : b ≤ a) :
      0 ≤ mirror c (delta l) a b := by
    by_cases he : (a+b)%2 = l%2
    · obtain ⟨t, rfl⟩ : ∃ t, a = 2*t+b := ⟨(a-b)/2, by omega⟩
      have ini (i : ℕ) : 0 ≤ weighted c l i 0 := by
        apply div_nonneg _ (mul_pos (d_pos c lt hp i) (d_pos c lt hp 0)).le
        simp [mirror, extend, delta]
        split <;> simp
      have h := triangle c h0 hh hp mono _ ini (weighted_rows c h0 hh hp l) t b
      unfold weighted at h
      have hd := mul_pos (d_pos c lt hp (2*t+b)) (d_pos c lt hp b)
      simpa only [div_mul_cancel₀ _ hd.ne'] using mul_nonneg h hd.le
    rw [zero_wrong_parity c h0 lt a b l he]
  have allK (l : ℕ) (hl : l%2 = 0) (a b : ℕ) : 0 ≤ mirror c (delta l) a b := by
    by_cases h : b ≤ a
    · exact evenK l hl a b h
    rw [mirror_symm]
    exact evenK l hl b a (by omega)
  by_cases he : (i+j)%2 = k%2
  · by_cases hk : k%2 = 0
    · exact allK k hk i j
    by_cases hj : j%2 = 0
    · exact nonneg_swap c h0 lt hp i j k (allK j hj i k)
    rw [mirror_symm]
    exact nonneg_swap c h0 lt hp j i k (allK i (by omega) j k)
  rw [zero_wrong_parity c h0 lt i j k he]

end

open Filter Topology

-- Interpolate positive-index entries toward the constant half row.
private def perturb (c : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1-x)*c (i+1) + x/2

private theorem perturb_zero (c : ℕ → ℝ) (h0 : c 0 = 0) : perturb c 0 = c := by
  funext i
  cases i <;> simp [perturb, h0]

private theorem perturb_cont (c : ℕ → ℝ) (i : ℕ) : Continuous (fun x => perturb c x i) := by
  cases i <;> simp only [perturb] <;> fun_prop

private theorem extend_cont (c : ℕ → ℝ) (h0 : c 0 = 0) (hh : ∀ i, c i ≤ 1/2)
    (b : ℕ → ℝ) (j i : ℕ) : ContinuousAt (fun x => extend (perturb c x) b j i) 0 := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    cases j with
    | zero => simp only [extend]; exact continuousAt_const
    | succ j =>
      simp only [extend]
      have H (l : ℕ) : ContinuousAt (fun x => perturb c x l) 0 := (perturb_cont c l).continuousAt
      apply ContinuousAt.div
      · exact (((continuousAt_const.sub (H i)).mul (ih j (by omega) (i+1))).add
          ((H i).mul (ih j (by omega) (i-1)))).sub ((H j).mul (ih (j-1) (by omega) i))
      · exact continuousAt_const.sub (H j)
      · change 1 - perturb c 0 j ≠ 0
        rw [perturb_zero c h0]
        linarith [hh j]

/-- Nonnegative product coefficients when the backward steps are bounded by one half
and are nondecreasing on each parity class. The limiting argument includes the Taylor row. -/
theorem nonneg_of_parity (c : ℕ → ℝ) (h0 : c 0 = 0) (hh : ∀ i, c i ≤ 1/2)
    (hp : ∀ i, 0 ≤ c i) (mono : ∀ i, c i ≤ c (i+2)) : Nonnegative c := by
  intro i j k
  have ht : ContinuousAt (fun x => mirror (perturb c x) (delta k) i j) 0 := by
    by_cases h : j ≤ i
    · simp only [mirror, ite_eq_left h]
      exact extend_cont c h0 hh _ _ _
    simp only [mirror, ite_eq_right h]
    exact extend_cont c h0 hh _ _ _
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ mirror (perturb c x) (delta k) i j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
    change 0 < x at hx
    change x < 1 at hx'
    have hx₁ := (sub_pos.mpr hx').le
    have upper (l : ℕ) : perturb c x l ≤ 1/2 := by
      cases l with
      | zero => norm_num [perturb]
      | succ l =>
        rw [perturb]
        linarith only [mul_le_mul_of_nonneg_left (hh (l+1)) hx₁]
    apply parity_triangle (perturb c x) rfl upper _ _ i j k
    · intro l
      rw [perturb]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hx₁ (hp _)) (half_pos hx)
    · intro l
      cases l with
      | zero =>
        rw [perturb, perturb]
        exact add_nonneg (mul_nonneg hx₁ (hp _)) (half_pos hx).le
      | succ l =>
        rw [perturb, perturb]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (mono _) hx₁) _
  simpa only [coeff, perturb_zero c h0] using ge_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 0)) he

end RadiiPolynomial.Recurrence.Linearization
