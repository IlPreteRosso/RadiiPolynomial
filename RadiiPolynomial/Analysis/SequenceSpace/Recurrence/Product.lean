import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basic
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Columns
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.CommutingColumns

/-!
# From the coordinate row to a bounded product

Form the coordinate shift S on the atoms and the operators Pₙ(S). They commute,
and the n-th one takes the constant to the n-th atom. To extend this assignment
to the whole coefficient space we still need a uniform estimate. For each output
coordinate the two inputs satisfy the same recurrence. The exact weighted test uses absolute
column sums. Nonnegative mass-one columns give one way of verifying the test.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis lpOneAlg

section Action
variable {w : ℕ → ℝ} [PosWeight w] (c : ℕ → ℝ)
  (h0 : c 0 = 0) (hp : ∀ n, 0 ≤ c n) (hh : ∀ n, 1 - c n ≠ 0)
  (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i * w j)

include hp hw hm in
/-- Each generator column costs at most w 1 times the weight of the input mode. -/
theorem norm_generatorColumn_le (hupper : ∀ i, c i ≤ 1) (n : ℕ) : ‖generatorColumn c w n‖ ≤ w 1 * w n := by
  have h1 : 0 ≤ 1-c n := sub_nonneg.mpr (hupper n)
  have h2 : w (n+1) ≤ w 1 * w n := by rw [mul_comm]; exact hm n 1
  have h3 := (hw (show n-1 ≤ n+1 by omega)).trans h2
  unfold generatorColumn
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (hp n),
    norm_atom, norm_atom]
  exact (add_le_add (mul_le_mul_of_nonneg_left h2 h1)
    (mul_le_mul_of_nonneg_left h3 (hp n))).trans (by rw [← add_mul, sub_add_cancel, one_mul])

private def action (S : Space w →L[ℝ] Space w) : ℕ → Space w →L[ℝ] Space w
  | 0 => 1
  | 1 => S
  | m+2 => (1-c (m+1))⁻¹ • (S * action S (m+1) - c (m+1) • action S m)

variable (S : Space w →L[ℝ] Space w)

private theorem action_comm (T : Space w →L[ℝ] Space w) (h : Commute T S) (m : ℕ) :
    Commute T (action c S m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rw [action]; exact Commute.one_right _
    | 1 => rw [action]; exact h
    | k+2 =>
      rw [action]
      exact ((h.mul_right (ih (k+1) (by omega))).sub_right
        ((ih k (by omega)).smul_right _)).smul_right _

include h0 hh in
private theorem action_step (m : ℕ) :
    (1-c m) • action c S (m+1) + c m • action c S (m-1) = S * action c S m := by
  cases m with
  | zero => simp [action, h0]
  | succ k =>
    have hn := hh (k+1)
    rw [action.eq_3 c S k, smul_inv_smul₀ hn, Nat.add_sub_cancel, sub_add_cancel]

include h0 hh in
private theorem action_seed (hs : ∀ n, S (atom w n) = generatorColumn c w n) (m : ℕ) :
    action c S m (atom w 0) = atom w m := by
  apply eq_of_recurrence (c := c) hh
    (fun j => action c S j (atom w 0)) (atom w) S rfl _ _ m
  · intro n
    exact DFunLike.congr_fun (action_step c h0 hh S n) (atom w 0)
  · intro n
    exact (hs n).symm

include hh h0 in
private theorem action_exists {L : ℝ} (hl : ∀ n, ‖generatorColumn c w n‖ ≤ L * w n) :
    ∃ A : ℕ → Space w →L[ℝ] Space w, (∀ m, A m (atom w 0) = atom w m) ∧
      (∀ m n, Commute (A m) (A n)) ∧ A 0 = 1 ∧
      ∀ m n, (1-c m) • A (m+1) (atom w n) + c m • A (m-1) (atom w n) =
        (1-c n) • A m (atom w (n+1)) + c n • A m (atom w (n-1)) := by
  let J := ofColumns hl
  have hj : ∀ n, J (atom w n) = generatorColumn c w n := ofColumns_atom _
  refine ⟨action c J, action_seed c h0 hh J hj,
    fun m n => action_comm c J _ (action_comm c J J (Commute.refl _) m).symm n,
    action.eq_1 c J, ?_⟩
  intro m n
  have eq := (action_comm c J J (Commute.refl _) m).eq
  have f := DFunLike.congr_fun ((action_step c h0 hh J m).trans eq) (atom w n)
  change (1-c m) • action c J (m+1) (atom w n) +
    c m • action c J (m-1) (atom w n) = action c J m (J (atom w n)) at f
  rwa [hj, generatorColumn, map_add, map_smul, map_smul] at f
end Action

variable {c w : ℕ → ℝ} [PosWeight w]

private def Entries (c : ℕ → ℝ) (A : ℕ → Space w →L[ℝ] Space w) : Prop :=
  ∀ m n, (1-c m) • A (m+1) (atom w n) + c m • A (m-1) (atom w n) =
    (1-c n) • A m (atom w (n+1)) + c n • A m (atom w (n-1))

private def entry (A : ℕ → Space w →L[ℝ] Space w) (m n k : ℕ) :=
  toRealSeq (A m (atom w n)) k

variable {A : ℕ → Space w →L[ℝ] Space w}

private theorem entry_step (h : Entries c A) (m n k : ℕ) :
    (1-c m) * entry A (m+1) n k + c m * entry A (m-1) n k =
    (1-c n) * entry A m (n+1) k + c n * entry A m (n-1) k := by
  have eq := congrArg (fun x => toRealSeq x k) (h m n)
  simpa only [entry, toRealSeq_add, toRealSeq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using eq

private theorem entry_base (h : A 0 = 1) (n k : ℕ) :
    entry A 0 n k = if k = n then 1 else 0 := by
  unfold entry
  rw [h]
  change toRealSeq (atom w n) k = _
  rw [atom, toRealSeq_single]

/-- The scalar coefficient series has weighted absolute mass equal to its norm. -/
theorem hasSum_abs_coeff (x : Space w) :
    HasSum (fun k => |toRealSeq x k| * w k) ‖x‖ := by
  have eq (k : ℕ) : |toRealSeq x k| * w k = ‖x k‖ := by
    rw [norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight, Real.norm_eq_abs]
  simpa only [eq, norm_eq_tsum] using (summable_norm x).hasSum

variable {B : Space w →L[ℝ] Space w →L[ℝ] Space w}

private theorem forced_entries (h0 : c 0 = 0) (hh : ∀ n, 1 - c n ≠ 0) (hb : IsProduct c B) :
    Entries c (fun n => B (atom w n)) := by
  have co : B.flip (atom w 1) = B (atom w 1) := by
    apply ext_on_generator (c := c) hh _ _ (B (atom w 1))
    · rw [ContinuousLinearMap.flip_apply, hb.unit, hb.gen]
      simp [generatorColumn, h0]
    · intro i
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, ← hb.gen, hb.assoc]
    · intro i; rw [← hb.gen]
  intro i j
  have h : B (generatorColumn c w i) (atom w j) = B (atom w i) (generatorColumn c w j) := by
    rw [← hb.gen, ← hb.gen, ← co]
    change B (B (atom w i) (atom w 1)) (atom w j) = B (atom w i) (B (atom w j) (atom w 1))
    rw [hb.assoc]
    exact congrArg (B (atom w i)) (DFunLike.congr_fun co (atom w j)).symm
  simp only [generatorColumn, map_add, map_smul] at h
  exact h

open Linearization

private theorem entry_eq (hc : ∀ n, 1 - c n ≠ 0)
    (base : A 0 = 1) (step : Entries c A) (i j k : ℕ) :
    entry A i j k = coeff c i j k := by
  let X := fun a : ℕ → ℝ => fun n => (1-c n) * a (n+1) + c n * a (n-1)
  apply congrFun (eq_of_recurrence hc (fun i j => entry A i j k)
    (fun i j => coeff c i j k) X _ _ _ i) j
  · funext n
    rw [entry_base base, coeff_zero]
  · intro m
    funext n
    exact entry_step step m n k
  · intro m
    funext n
    exact coeff_step c hc m n k

/-- Every bounded realization of this product has the prescribed finite columns. -/
theorem IsProduct.coeff_atom (hb : IsProduct c B) (h0 : c 0 = 0)
    (hc : ∀ n, 1 - c n ≠ 0) (i j k : ℕ) :
    toRealSeq (B (atom w i) (atom w j)) k = coeff c i j k :=
  entry_eq hc (A := fun n => B (atom w n)) (by ext x; exact hb.unit x)
    (forced_entries h0 hc hb) i j k

/-- Absolute column cost. The sum is supported in degrees at most i+j. -/
def ColumnBound (c w : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i j, ∑' k, |coeff c i j k| * w k ≤ C * w i * w j

private theorem generator_entry (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0)
    (n k : ℕ) : toRealSeq (generatorColumn c w n) k = coeff c 1 n k := by
  have h := coeff_step c hc 0 n k
  simp only [h0, Nat.zero_add, sub_zero, one_mul, zero_mul, add_zero, coeff_zero] at h
  rw [h]
  simp only [generatorColumn, atom, toRealSeq_add, toRealSeq_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, toRealSeq_single]

/-- On arbitrary positive weights the column test is exact. The first slice
already bounds the coordinate operator. No boundedness or sign assumption on
that operator is a separate input. -/
theorem product_bound_iff (h0 : c 0 = 0) (hc : ∀ i, 1 - c i ≠ 0) {C : ℝ} :
    (∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w,
      IsProduct c B ∧ (∀ x y, B x y = B y x) ∧ ‖B‖ ≤ C) ↔ ColumnBound c w C := by
  constructor
  · rintro ⟨B, ⟨hb, _, bound⟩, _⟩ i j
    have hC := (norm_nonneg B).trans bound
    have h := hasSum_abs_coeff (B (atom w i) (atom w j))
    simp only [hb.coeff_atom h0 hc] at h
    rw [h.tsum_eq]
    exact (norm_le_iff _ (mul_nonneg hC (PosWeight.weight_pos i).le)).mp
      ((norm_le_iff B hC).mp bound i) j
  intro price
  have hC : 0 ≤ C := by
    have h := (tsum_nonneg fun k => mul_nonneg (abs_nonneg (coeff c 0 0 k))
      (PosWeight.weight_pos (w := w) k).le).trans (price 0 0)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (PosWeight.weight_pos 0))
      (PosWeight.weight_pos 0)
  have hJ (j : ℕ) : ‖generatorColumn c w j‖ ≤ C * w 1 * w j := by
    have h := hasSum_abs_coeff (generatorColumn c w j)
    simp only [generator_entry h0 hc] at h
    exact h.tsum_eq.symm.trans_le (price 1 j)
  obtain ⟨A, seed, comm, idA, step⟩ := action_exists c h0 hc hJ
  have priceA (i : ℕ) : ‖A i‖ ≤ C * w i := by
    rw [norm_le_iff _ (mul_nonneg hC (PosWeight.weight_pos i).le)]
    intro j
    have h : HasSum (fun k => |entry A i j k| * w k) ‖A i (atom w j)‖ :=
      hasSum_abs_coeff _
    simp only [entry_eq hc idA step] at h
    exact h.tsum_eq.symm.trans_le (price i j)
  let B := ofColumns priceA
  obtain ⟨left, swap, assoc⟩ := product_of_commuting_columns seed comm (ofColumns_atom priceA)
  have isB : IsProduct c B := by
    refine ⟨left, assoc, fun n => ?_⟩
    have g := step 0 n
    simp only [h0, idA, zero_smul, sub_zero, one_smul, add_zero] at g
    rw [show B (atom w 1) = A 1 from ofColumns_atom priceA 1]
    exact g
  exact ⟨B, ⟨isB, swap, norm_ofColumns_le priceA hC⟩, fun _ h => h.1.unique hc isB⟩

omit [PosWeight w] in
/-- Nonnegative columns of mass one meet the weighted test at constant one. -/
theorem Linearization.Nonnegative.columnBound (hn : Nonnegative c) (hc : ∀ i, 1 - c i ≠ 0)
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i * w j) : ColumnBound c w 1 := by
  intro i j
  rw [one_mul]
  exact cost _ (coeff_mass_support c hc) hn w hw hm i j

/-- Suppose 0 = c₀ ≤ c₁ ≤ … ≤ 1/2 and the positive weight is nondecreasing and
submultiplicative. The coordinate row then constructs the product. Its expansion on each pair of
atoms is nonnegative, has sum one, and vanishes in degrees above the sum of the inputs.
Uniqueness holds even among bounded products without an assumed price. -/
theorem exists_product {w : ℕ → ℝ} [PosWeight w] (c : ℕ → ℝ) (h0 : c 0 = 0)
    (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i * w j) :
    ∃ B : Space w →L[ℝ] Space w →L[ℝ] Space w, IsProduct c B ∧
      (∀ D, IsProduct c (w := w) D → B = D) ∧ (∀ x y, B x y = B y x) ∧ ‖B‖ ≤ 1 ∧
      ∀ i j, let t := toRealSeq (B (atom w i) (atom w j))
             HasSum t 1 ∧ (∀ k, i+j < k → t k = 0) ∧ ∀ k, 0 ≤ t k := by
  have hc : ∀ i, 1 - c i ≠ 0 := fun i => by linarith [hh i]
  have hn := nonneg_of_monotone c h0 mono hh
  obtain ⟨B, ⟨hB, swap, hnorm⟩, _⟩ :=
    (product_bound_iff h0 hc).mpr (hn.columnBound hc hw hm)
  refine ⟨B, hB, fun _ hd => hB.unique hc hd, swap, hnorm, ?_⟩
  intro i j
  have hb : toRealSeq (B (atom w i) (atom w j)) = coeff c i j :=
    funext (hB.coeff_atom h0 hc i j)
  rw [hb]
  exact ⟨(coeff_mass_support c hc i j).1, (coeff_mass_support c hc i j).2, hn i j⟩

/-- The highest coefficient satisfies the forward recurrence without monotonicity. -/
theorem IsProduct.leading_coefficient (h0 : c 0 = 0) (hh : ∀ n, 1 - c n ≠ 0) (hb : IsProduct c B) (m n : ℕ) :
    (1-c m) * toRealSeq (B (atom w (m+1)) (atom w n)) (m+1+n) =
      (1-c n) * toRealSeq (B (atom w m) (atom w (n+1))) (m+(n+1)) := by
  let A (i : ℕ) := B (atom w i)
  have ha : A 0 = 1 := by ext x; exact hb.unit x
  have hs : Entries c A := forced_entries h0 hh hb
  have up := Linearization.mass_support c hh (entry A) (entry_base ha) (entry_step hs)
  have eq := entry_step hs m n (m+1+n)
  rw [(up (m-1) n).2 _ (by omega), (up m (n-1)).2 _ (by omega),
    mul_zero, mul_zero, add_zero, add_zero, show m+1+n = m+(n+1) by omega] at eq
  rw [show m+1+n = m+(n+1) by omega]
  exact eq

/-- At any geometric weight the absolute top coefficient is bounded by the bilinear norm. -/
theorem leading_coefficient_le_norm {ν : ℝ} (hw : ∀ n, w n = ν^n) (B : Space w →L[ℝ] Space w →L[ℝ] Space w)
    (m n : ℕ) :
    |toRealSeq (B (atom w m) (atom w n)) (m+n)| ≤ ‖B‖ := by
  have h := norm_apply_le_norm (B (atom w m) (atom w n)) (m+n)
  rw [norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight, Real.norm_eq_abs] at h
  have he := ((B (atom w m)).le_opNorm (atom w n)).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm (atom w m)) (norm_nonneg _))
  rw [norm_atom, norm_atom, mul_assoc, show w m * w n = w (m+n) by rw [hw, hw, hw, pow_add]] at he
  exact le_of_mul_le_mul_right (h.trans he) (PosWeight.weight_pos _)

end RadiiPolynomial.Recurrence
