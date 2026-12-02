import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Moments
import RadiiPolynomial.Algebra.Polynomial.Legendre.GauntProduct
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.BilinearLift
import Mathlib.Topology.Algebra.Algebra

/-! The finite Gaunt columns and their bounded extension to weighted Legendre series. -/

noncomputable section

namespace RadiiPolynomial.Legendre

open lpOneAlg

/-- The weighted mass bound on the normalized Gaunt columns. -/
class GauntWeight (w : ℕ → ℝ) : Prop where
  /-- The weighted mass of each product column is bounded by the two input weights. -/
  mass_le (m n : ℕ) :
    ∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : ℝ) * w k ≤ w m * w n

/-- Pointwise weight domination throughout the degree range suffices for the mass bound. -/
theorem GauntWeight.of_degree_bound {w : ℕ → ℝ}
    (h : ∀ m n k, k ≤ m + n → w k ≤ w m * w n) : GauntWeight w where
  mass_le m n := calc
    _ ≤ ∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : ℝ) * (w m * w n) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (h m n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (by exact_mod_cast gaunt_nonneg m n k)
    _ = w m * w n := by
      rw [← Finset.sum_mul, show (∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : ℝ)) = 1 by
        exact_mod_cast gaunt_mass m n, one_mul]

instance : GauntWeight (unitWeight (M := ℕ)) :=
  GauntWeight.of_degree_bound (fun _ _ _ _ => by simp [unitWeight])

namespace Series

variable {K : Type*} {w : ℕ → ℝ}
variable [NontriviallyNormedField K] [NormedAlgebra ℝ K] [PosWeight w]

local instance : CharZero K := Algebra.charZero_of_charZero ℝ K

/-- One product column in the normalized Legendre basis. -/
def gauntColumn (m n : ℕ) : Series K w :=
  ∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : K) • atom k

/-- The exact weighted norm of a product column, using nonnegativity of the Gaunt entries. -/
theorem norm_gauntColumn (m n : ℕ) :
    ‖gauntColumn (K := K) (w := w) m n‖ =
      ∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : ℝ) * w k := by
  have hc (k : ℕ) : (gauntColumn (K := K) (w := w) m n).coeff k =
      if k ∈ Finset.range (m + n + 1) then (gaunt m n k : K) else 0 := by
    simp [gauntColumn, mul_ite]
  rw [norm_eq_tsum]
  simp_rw [hc]
  rw [tsum_eq_sum (s := Finset.range (m + n + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [ite_eq_left hk, ← map_ratCast (algebraMap ℝ K), norm_algebraMap', Real.norm_eq_abs,
      abs_of_nonneg (by exact_mod_cast gaunt_nonneg m n k)]
  · intro k hk
    simp [hk]

variable [CompleteSpace K]

private def evalAtom (s : ℝ) (n : ℕ) : K := algebraMap ℝ K (evalRecurrence s n)

omit [CompleteSpace K] in
private theorem norm_evalAtom_le (s : ℝ) (hs : |s| ≤ 1) (n : ℕ) :
    ‖evalAtom (K := K) s n‖ ≤ 1 := by
  rw [evalAtom, norm_algebraMap', Real.norm_eq_abs]
  exact evalRecurrence_abs_le_one hs n

omit [CompleteSpace K] in
private theorem evalColumn_bound (s : ℝ) (hs : |s| ≤ 1) {C : ℝ}
    (hC : ∀ n, 1 ≤ C * w n) (n : ℕ) :
    ‖evalAtom (K := K) s n‖ ≤
      C * FiberTrivialization.weight (E := WeightedScalar K w) n := by
  rw [WeightedScalar.fiberTrivialization_weight]
  exact (norm_evalAtom_le s hs n).trans (hC n)

omit [PosWeight w] in
private theorem exists_evalBound [WeightFloor w] : ∃ C : ℝ, ∀ n, 1 ≤ C * w n := by
  obtain ⟨δ, hδ, hw⟩ := WeightFloor.exists_pos_le (w := w)
  exact ⟨δ⁻¹, fun n => by rw [← div_eq_inv_mul]; exact (one_le_div hδ).mpr (hw n)⟩

/-- The bounded interval evaluation before proving multiplicativity. -/
private def evalLinear [WeightFloor w] (s : ℝ) (hs : |s| ≤ 1) : Carrier K w →L[K] K :=
  liftCLM (evalAtom s) (exists_evalBound (w := w)).choose
    (evalColumn_bound s hs (exists_evalBound (w := w)).choose_spec)

private theorem evalLinear_atom [WeightFloor w] (s : ℝ) (hs : |s| ≤ 1) (n : ℕ) :
    evalLinear (w := w) s hs (single n (1 : K)) = algebraMap ℝ K (evalRecurrence s n) := by
  simp [evalLinear, evalAtom]

private theorem evalLinear_real_smul [WeightFloor w] (s : ℝ) (hs : |s| ≤ 1) (x : Series K w) :
    evalLinear s hs x.toCarrier = ∑' n, evalRecurrence s n • x.coeff n := by
  change (∑' n, x.coeff n * algebraMap ℝ K (evalRecurrence s n)) = _
  apply tsum_congr
  intro n
  rw [Algebra.smul_def, mul_comm]

/-- The interval observations separate series before the ring is bundled. -/
private theorem evalLinear_ext [WeightFloor w] {x y : Series K w}
    (h : ∀ s (hs : |s| ≤ 1), evalLinear s hs x.toCarrier = evalLinear s hs y.toCarrier) :
    x = y := by
  apply Internal.ext_of_tsum_eq
  intro s hs
  rw [← evalLinear_real_smul s hs x, ← evalLinear_real_smul s hs y, h s hs]

variable [GauntWeight w]

omit [CompleteSpace K] in
private theorem gauntColumn_bound (m n : ℕ) :
    ‖(gauntColumn (K := K) (w := w) m n).toCarrier‖ ≤
      1 * FiberTrivialization.weight (E := WeightedScalar K w) m *
        FiberTrivialization.weight (E := WeightedScalar K w) n := by
  change ‖gauntColumn (K := K) (w := w) m n‖ ≤ _
  rw [norm_gauntColumn, WeightedScalar.fiberTrivialization_weight,
    WeightedScalar.fiberTrivialization_weight, one_mul]
  exact GauntWeight.mass_le m n

private def product : Carrier K w →L[K] Carrier K w →L[K] Carrier K w :=
  liftBilinear (fun m n => (gauntColumn m n).toCarrier) 1 zero_le_one gauntColumn_bound

private theorem norm_product_le : ‖product (K := K) (w := w)‖ ≤ 1 :=
  norm_liftBilinear_le _ _ _ _

instance : One (Series K w) := ⟨atom 0⟩
instance : Mul (Series K w) := ⟨fun x y => ofCarrier (product x.toCarrier y.toCarrier)⟩

/-- Multiplication of basis atoms is precisely the finite Gaunt expansion. -/
theorem atom_mul (m n : ℕ) : atom (K := K) (w := w) m * atom n =
    ∑ k ∈ Finset.range (m + n + 1), (gaunt m n k : K) • atom k := by
  apply carrierIso.injective
  change product (single m 1) (single n 1) = (gauntColumn m n).toCarrier
  simp [product]

variable [WeightFloor w]

omit [GauntWeight w] in
private theorem eval_one (s : ℝ) (hs : |s| ≤ 1) :
    evalLinear s hs (1 : Series K w).toCarrier = 1 := by
  change evalLinear s hs (single 0 (1 : K)) = _
  rw [evalLinear_atom, evalRecurrence, map_one]

private theorem eval_mul (s : ℝ) (hs : |s| ≤ 1) (x y : Series K w) :
    evalLinear s hs (x * y).toCarrier = evalLinear s hs x.toCarrier * evalLinear s hs y.toCarrier := by
  apply map_mul_of_single product (evalLinear s hs) _ x.toCarrier y.toCarrier
  intro m n
  rw [show product (K := K) (w := w) (single m 1) (single n 1) =
    (gauntColumn m n).toCarrier by simp [product]]
  let L := (evalLinear (K := K) (w := w) s hs).comp
    carrierIso.toContinuousLinearEquiv.toContinuousLinearMap
  change L (gauntColumn m n) = _
  rw [gauntColumn, map_sum]
  have hL (k : ℕ) : L (atom k) = algebraMap ℝ K (evalRecurrence s k) :=
    evalLinear_atom s hs k
  simp only [map_smul, smul_eq_mul, hL, evalLinear_atom]
  simpa only [map_sum, map_mul, map_ratCast] using
    congrArg (algebraMap ℝ K) (gaunt_product_eval s m n)

instance : CommRing (Series K w) where
  mul_assoc x y z := evalLinear_ext (fun s hs => by simp only [eval_mul, mul_assoc])
  mul_comm x y := evalLinear_ext (fun s hs => by simp only [eval_mul, mul_comm])
  one_mul x := evalLinear_ext (fun s hs => by simp only [eval_mul, eval_one, one_mul])
  mul_one x := evalLinear_ext (fun s hs => by simp only [eval_mul, eval_one, mul_one])
  left_distrib x y z := carrierIso.injective (map_add (product x.toCarrier) y.toCarrier z.toCarrier)
  right_distrib x y z := carrierIso.injective (by
    change product (x.toCarrier + y.toCarrier) z.toCarrier = _
    rw [map_add]
    rfl)
  zero_mul x := carrierIso.injective (by
    change product 0 x.toCarrier = 0
    rw [map_zero]
    rfl)
  mul_zero x := carrierIso.injective (map_zero (product x.toCarrier))

instance : NormedCommRing (Series K w) :=
  { (inferInstance : NormedAddCommGroup (Series K w)),
    (inferInstance : CommRing (Series K w)) with
    norm_mul_le x y := by
      change ‖product x.toCarrier y.toCarrier‖ ≤ ‖x.toCarrier‖ * ‖y.toCarrier‖
      simpa only [one_mul] using
        (product (K := K) (w := w)).le_of_opNorm₂_le_of_le
          (x := x.toCarrier) (y := y.toCarrier) norm_product_le le_rfl le_rfl }

instance : NormedAlgebra K (Series K w) where
  __ := Algebra.ofModule
    (fun r x y => carrierIso.injective (by
      change product (r • x.toCarrier) y.toCarrier = r • product x.toCarrier y.toCarrier
      rw [map_smul, smul_apply]))
    (fun r x y => carrierIso.injective (by
      change product x.toCarrier (r • y.toCarrier) = r • product x.toCarrier y.toCarrier
      exact map_smul (product x.toCarrier) r y.toCarrier))
  norm_smul_le := norm_smul_le

/-- The continuous algebra character at a real parameter in the orthogonality interval. -/
def evaluate (s : ℝ) (hs : |s| ≤ 1) : Series K w →A[K] K where
  toAlgHom := AlgHom.ofLinearMap
    ((evalLinear s hs).comp carrierIso.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    (eval_one s hs) (eval_mul s hs)
  cont := (evalLinear s hs).continuous.comp carrierIso.continuous

/-- The bundled character evaluates a series by summing its scalar polynomial terms. -/
theorem evaluate_apply (s : ℝ) (hs : |s| ≤ 1) (x : Series K w) :
    evaluate s hs x = ∑' n, x.coeff n * algebraMap ℝ K (evalRecurrence s n) :=
  rfl

/-- Evaluation sends each normalized atom to its Legendre polynomial value. -/
@[simp] theorem evaluate_atom (s : ℝ) (hs : |s| ≤ 1) (n : ℕ) :
    evaluate s hs (atom (K := K) (w := w) n) = algebraMap ℝ K (evalRecurrence s n) :=
  evalLinear_atom s hs n

/-- Interval evaluation is contractive when every weight is at least one. -/
theorem norm_evaluate_apply_le (s : ℝ) (hs : |s| ≤ 1) (hw : ∀ n, 1 ≤ w n) (x : Series K w) :
    ‖evaluate s hs x‖ ≤ ‖x‖ := by
  change ‖evalLinear s hs x.toCarrier‖ ≤ ‖x.toCarrier‖
  let h := evalColumn_bound (K := K) s hs (C := 1) (by simpa using hw)
  have heq : evalLinear (w := w) s hs = liftCLM (evalAtom s) 1 h := by
    exact continuousLinearMap_ext (fun n => by
      rw [evalLinear_atom, liftCLM_single, one_smul]; rfl)
  rw [heq]
  simpa only [one_mul] using norm_liftCLM_apply_le (evalAtom s) 1 h x.toCarrier

/-- Two series agreeing under every interval character have the same coefficients. -/
theorem evaluate_ext {x y : Series K w}
    (h : ∀ s (hs : |s| ≤ 1), evaluate s hs x = evaluate s hs y) : x = y :=
  evalLinear_ext h

end Series
end RadiiPolynomial.Legendre
