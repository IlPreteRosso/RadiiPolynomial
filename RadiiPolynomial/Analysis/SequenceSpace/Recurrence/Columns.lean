import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Linearization
import Mathlib.Tactic.Ring

/-!
# Finite columns from the two generator actions

For fixed output k, the coefficient in Pᵢ Pⱼ solves the same three-term
equation in i and j. The initial row is the point mass at k.
See Szwarc (2003), Proposition 1, here in the unscaled coordinates.
There is no weight or sign premise in this construction.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Linearization

/-- Arrays indexed by two input degrees. -/
abbrev Grid := ℕ → ℕ → ℝ

/-- Difference of the two actions of the coordinate. -/
def row (c : ℕ → ℝ) (i j : ℕ) (u : Grid) : ℝ :=
  (1 - c i) * u (i+1) j + c i * u (i-1) j -
    ((1 - c j) * u i (j+1) + c j * u i (j-1))

/-- Solve for successive layers from the supplied boundary. -/
def extend (c b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b
  | j+1 => fun i =>
    ((1 - c i) * extend c b j (i+1) + c i * extend c b j (i-1) -
       c j * extend c b (j-1) i) / (1 - c j)

/-- The symmetric array obtained by solving on one triangle. -/
def mirror (c b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then extend c b j i else extend c b i j

/-- Reflection interchanges the two input indices. -/
theorem mirror_symm (c b : ℕ → ℝ) (i j : ℕ) : mirror c b i j = mirror c b j i := by
  unfold mirror
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [h]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- Both actions coincide, including on the diagonal. -/
theorem mirror_rows (c b : ℕ → ℝ) (hc : ∀ j, 1 - c j ≠ 0) (i j : ℕ) :
    row c i j (mirror c b) = 0 := by
  have lower (k l : ℕ) (h : l < k) : row c k l (mirror c b) = 0 := by
    unfold row mirror
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      extend, mul_div_cancel₀ _ (hc l)]
    ring
  rcases lt_trichotomy i j with h | h | h
  · have hl := lower j i h
    unfold row at hl ⊢
    rw [mirror_symm c b (i+1) j, mirror_symm c b (i-1) j,
        mirror_symm c b i (j+1), mirror_symm c b i (j-1)]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hl).symm
  · subst j
    unfold row
    rw [mirror_symm c b (i+1) i, mirror_symm c b (i-1) i, sub_self]
  · exact lower i j h


/-- Initial data selecting one output. -/
def delta (k i : ℕ) : ℝ := if k = i then 1 else 0

/-- Coefficient of Pₖ in Pᵢ Pⱼ. Only finitely many recurrence steps enter. -/
def coeff (c : ℕ → ℝ) (i j k : ℕ) : ℝ := mirror c (delta k) i j

/-- Nonnegative linearization of every product, with zeros allowed. -/
def Nonnegative (c : ℕ → ℝ) : Prop := ∀ i j k, 0 ≤ coeff c i j k

/-- Multiplication by the constant has the prescribed boundary. -/
theorem coeff_zero (c : ℕ → ℝ) (j k : ℕ) : coeff c 0 j k = if k = j then 1 else 0 := by
  rw [coeff, mirror_symm]
  simp [mirror, extend, delta]

/-- The coefficient recurrence holds before the Banach algebra has been constructed. -/
theorem coeff_step (c : ℕ → ℝ) (hc : ∀ i, 1 - c i ≠ 0) (i j k : ℕ) :
    (1-c i)*coeff c (i+1) j k + c i*coeff c (i-1) j k =
    (1-c j)*coeff c i (j+1) k + c j*coeff c i (j-1) k :=
  sub_eq_zero.mp (mirror_rows c (delta k) hc i j)

/-- Signed mass and degree support are independent of nonnegativity. -/
theorem coeff_mass_support (c : ℕ → ℝ) (hc : ∀ i, 1 - c i ≠ 0) (i j : ℕ) :
    HasSum (coeff c i j) 1 ∧ ∀ k, i+j<k → coeff c i j k = 0 :=
  mass_support c hc (coeff c) (coeff_zero c) (coeff_step c hc) i j

/-- The classical monotone criterion for signs, including the recurrence of powers. -/
theorem nonneg_of_monotone (c : ℕ → ℝ) (h0 : c 0 = 0) (hm : Monotone c)
    (hh : ∀ i, c i ≤ 1/2) : Nonnegative c := by
  intro i j k
  have hc : ∀ i, 1 - c i ≠ 0 := fun i => by linarith [hh i]
  apply nonneg_of_symmetric_rows c h0 hm hh (fun i j => coeff c i j k)
    (mirror_symm _ _) _ (fun m n => coeff_step c hc m n k) i j
  intro n
  rw [coeff_zero]
  split <;> norm_num

end RadiiPolynomial.Recurrence.Linearization
