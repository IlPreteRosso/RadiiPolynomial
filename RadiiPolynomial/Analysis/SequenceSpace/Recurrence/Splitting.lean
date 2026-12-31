import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Geometric

/-!
# Splitting a series into a constant and a multiple of the coordinate

The character at zero selects the scalar remainder. Its value need not
equal the coefficient at degree zero. The column criterion constructs the
quotient and the generator law gives compatibility with the product.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis Filter Topology

/-- Solve f = a + x y for the scalar a and the series y. The scalar output is a character,
and the series output obeys the divided difference rule.
The scalar functional has norm at most one. The bound K concerns the series output. -/
def HasBoundedDivision {w : ℕ → ℝ} [PosWeight w] (B : Space w →L[ℝ] Space w →L[ℝ] Space w) (K : ℝ) : Prop :=
  ∃ (F : Space w →L[ℝ] ℝ) (Q : Space w →L[ℝ] Space w), ‖F‖ ≤ 1 ∧ ‖Q‖ ≤ K ∧
    (∀ x (a : ℝ) y, x = a • atom w 0 + B (atom w 1) y ↔ F x = a ∧ Q x = y) ∧
    (∀ x y, F (B x y) = F x * F y) ∧
    ∀ x y, Q (B x y) = F x • Q y + B (Q x) y

variable {c w : ℕ → ℝ} [PosWeight w]
variable {B : Space w →L[ℝ] Space w →L[ℝ] Space w}

/-- The residual after division is a scalar multiple of the unit. This follows from
the generator columns alone, without a multiplication table or a realization theorem. -/
theorem IsProduct.division_of_columns (hB : IsProduct c B) (hr : ∀ n, 1 - c n ≠ 0)
    (Q : Space w →L[ℝ] Space w) (q0 : Q (atom w 0) = 0)
    (hQ : ∀ n, Q (generatorColumn c w n) = atom w n) :
    ∃ E : Space w →L[ℝ] ℝ, E (atom w 0) = 1 ∧ (∀ x, E (B (atom w 1) x) = 0) ∧
      (∀ x (a : ℝ) y, x = a • atom w 0 + B (atom w 1) y ↔ E x = a ∧ Q x = y) ∧
      (∀ x y, E (B x y) = E x * E y) ∧
      (∀ x y, Q (B x y) = E x • Q y + B (Q x) y) := by
  let S := B (atom w 1)
  have inv : Q.comp S = ContinuousLinearMap.id ℝ (Space w) := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨n, rfl⟩
    change Q (B (atom w 1) (atom w n)) = atom w n
    rw [hB.gen, hQ]
  have qi (x : Space w) : Q (S x) = x := DFunLike.congr_fun inv _
  let P := ContinuousLinearMap.id ℝ (Space w) - S.comp Q
  have p0 : P (atom w 0) = atom w 0 := by
    change atom w 0 - S (Q (atom w 0)) = atom w 0
    rw [q0, map_zero, sub_zero]
  have pS (x : Space w) : P (S x) = 0 := by
    change S x - S (Q (S x)) = 0
    rw [qi, sub_self]
  let E : Space w →L[ℝ] ℝ := (lpOneAlg.coeffCLM 0).comp P
  have hE : E (atom w 0) = 1 := by
    rw [show E (atom w 0) = lpOneAlg.coeffCLM 0 (P (atom w 0)) from rfl, p0,
      lpOneAlg.coeffCLM_apply, atom, lpOneAlg.toRealSeq_single, ite_eq_left rfl]
  have zero (x) : E (B (atom w 1) x) = 0 := by
    change lpOneAlg.coeffCLM 0 (P (S x)) = (0 : ℝ)
    rw [pS, map_zero]
  have decomp : P = E.smulRight (atom w 0) := by
    apply ext_on_generator hr _ _ (fun _ => 0)
    · simp [hE, p0]
    · intro n
      rw [← hB.gen]
      exact pS _
    · intro n
      rw [← hB.gen, ContinuousLinearMap.smulRight_apply, zero, zero_smul]
  have sp (x : Space w) : x = E x • atom w 0 + S (Q x) := by
    apply sub_eq_iff_eq_add.mp
    exact DFunLike.congr_fun decomp _
  have prod (x y : Space w) : B x y = E x • y + S (B (Q x) y) := by
    calc
      _ = B (E x • atom w 0 + S (Q x)) y := by rw [← sp x]
      _ = _ := by
        rw [map_add, map_smul]
        change E x • B (atom w 0) y + B (S (Q x)) y = _
        rw [hB.unit]
        exact congrArg (E x • y + ·) (hB.assoc _ _ _)
  refine ⟨E, hE, zero, ?_, ?_, ?_⟩
  · intro x a y
    constructor
    · intro h
      rw [h, map_add, map_smul, hE, zero, add_zero, smul_eq_mul, mul_one, map_add,
        map_smul, q0, smul_zero, zero_add, qi]
      trivial
    · rintro ⟨rfl, rfl⟩
      exact sp x
  · intro x y
    rw [prod, map_add, map_smul, zero, add_zero, smul_eq_mul]
  · intro x y
    rw [prod, map_add, map_smul, qi]

/-- For geometric weights with ν ≥ 1 and 0 = c₀ ≤ c₁ ≤ … ≤ 1/2, solving f = a + x y
with scalar norm bound one and series norm bound K, including both product laws, is
equivalent to the displayed inequality with the limiting recurrence coefficient. -/
theorem IsProduct.hasBoundedDivision_iff (hB : IsProduct c B)
    (h0 : c 0 = 0) (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    {b ν : ℝ} (ht : Tendsto c atTop (𝓝 b)) (hv : 1 ≤ ν) (hw : ∀ n, w n = ν^n)
    {K : ℝ} (hk : 0 ≤ K) :
    HasBoundedDivision B K ↔ 1 ≤ ((1-b)*ν - b/ν)*K := by
  rw [← division_geometric_iff c h0 hh hv hw mono ht K hk]
  constructor
  · rintro ⟨F, Q, _, hK, hi, _⟩
    refine ⟨Q, ((hi (atom w 0) 1 0).mp (by simp)).2, ?_, hK⟩
    intro n
    exact ((hi (generatorColumn c w n) 0 (atom w n)).mp (by rw [hB.gen, zero_smul, zero_add])).2
  · rintro ⟨Q, hq, hq', hkq⟩
    have floorW (n) : 1 ≤ w n := by rw [hw]; exact one_le_pow₀ hv
    obtain ⟨F, nf, fu, ft, _, fm⟩ := hB.observe 0 h0 hh floorW (by simp)
    have hr (n) : 1 - c n ≠ 0 := by linarith [hh n]
    obtain ⟨E, unit, zero, solve, mul, rule⟩ := hB.division_of_columns hr Q hq hq'
    have eq : F = E := by
      apply ext_on_generator hr _ _ (fun _ => 0)
      · rw [fu, unit]
      · intro n; rw [← hB.gen, fm, ft, zero_mul]
      · intro n; rw [← hB.gen, zero]
    exact ⟨E, Q, eq ▸ nf, hkq, solve, mul, rule⟩
end RadiiPolynomial.Recurrence
