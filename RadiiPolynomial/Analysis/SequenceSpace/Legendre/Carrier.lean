import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances

/-! Weighted scalar Legendre coefficients, before imposing a multiplication law. -/

noncomputable section

namespace RadiiPolynomial.Legendre

open lpOneAlg

/-- A positive uniform floor for the weights, used for interval evaluation and moments. -/
class WeightFloor (w : ℕ → ℝ) : Prop where
  exists_pos_le : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n

instance : WeightFloor (unitWeight (M := ℕ)) := ⟨⟨1, zero_lt_one, fun _ => le_rfl⟩⟩

/-- The existing weighted scalar ℓ¹ carrier used for Legendre coefficients. -/
abbrev Carrier (K : Type*) (w : ℕ → ℝ) [NormedField K] [PosWeight w] :=
  lpOneAlg ℕ (WeightedScalar K w)

/-- The marked Legendre series carries the weighted coefficient norm. Its product, when
admissible, is supplied by the Legendre table rather than additive-index convolution. -/
structure Series (K : Type*) (w : ℕ → ℝ) [NormedField K] [PosWeight w] where
  ofCarrier ::
  toCarrier : Carrier K w

namespace Series

variable {K : Type*} {w : ℕ → ℝ} [NormedField K] [PosWeight w]

private def equiv : Series K w ≃ Carrier K w where
  toFun := toCarrier
  invFun := ofCarrier
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup (Series K w) := equiv.normedAddCommGroup

private def addEquiv : Series K w ≃+ Carrier K w where
  __ := equiv
  map_add' _ _ := rfl

instance : NormedSpace K (Series K w) where
  __ := addEquiv.module K
  norm_smul_le r x := norm_smul_le r x.toCarrier

/-- The wrapper and the coefficient carrier have the same norm and linear structure. -/
def carrierIso : Series K w ≃ₗᵢ[K] Carrier K w where
  toLinearEquiv :=
    { toFun := toCarrier
      invFun := ofCarrier
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  norm_map' _ := rfl

instance [CompleteSpace K] : CompleteSpace (Series K w) :=
  (completeSpace_congr (e := (carrierIso (K := K) (w := w)).toLinearEquiv.toEquiv)
    carrierIso.isometry.isUniformEmbedding).mpr inferInstance

/-- The scalar coordinate of a series at the given degree. -/
def coeff (x : Series K w) (n : ℕ) : K := toRealSeq x.toCarrier n

/-- Legendre series with the same scalar coordinates are equal. -/
@[ext] theorem ext {x y : Series K w} (h : ∀ n, x.coeff n = y.coeff n) : x = y :=
  equiv.injective (ext_toRealSeq (funext h))

/-- The normalized Legendre atom at degree `n`. -/
def atom (n : ℕ) : Series K w := ofCarrier (single n 1)

/-- The normalized atom has scalar coefficient one at its own degree and zero elsewhere. -/
@[simp] theorem coeff_atom (n k : ℕ) :
    (atom (K := K) (w := w) n).coeff k = if k = n then 1 else 0 :=
  toRealSeq_single _ _ _

/-- Coefficient extraction commutes with subtraction. -/
@[simp] theorem coeff_sub (x y : Series K w) (n : ℕ) :
    (x - y).coeff n = x.coeff n - y.coeff n :=
  congr_fun (toRealSeq_sub x.toCarrier y.toCarrier) n

/-- Scalar multiplication acts on Legendre coefficients pointwise. -/
@[simp] theorem coeff_smul (r : K) (x : Series K w) (n : ℕ) :
    (r • x).coeff n = r * x.coeff n :=
  congr_fun (toRealSeq_smul r x.toCarrier) n

/-- Coefficient extraction commutes with finite sums. -/
@[simp] theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (a : ι → Series K w) (n : ℕ) :
    (∑ i ∈ s, a i).coeff n = ∑ i ∈ s, (a i).coeff n := by
  change toRealSeq (carrierIso.toLinearEquiv (∑ i ∈ s, a i)) n = _
  rw [map_sum, lpOneAlg.toRealSeq_finset_sum]
  rfl

/-- The series norm is the sum of the weighted scalar coefficient norms. -/
theorem norm_eq_tsum (x : Series K w) : ‖x‖ = ∑' n, ‖x.coeff n‖ * w n := by
  change ‖x.toCarrier‖ = _
  simp only [lpOneAlg.norm_eq_tsum, norm_eq_abs_toReal_mul_weight,
    WeightedScalar.fiberTrivialization_weight, coeff]

/-- Absolute summability in the unweighted scalar norm follows from a uniform weight floor. -/
theorem summable_norm_coeff [WeightFloor w] (x : Series K w) : Summable (fun n => ‖x.coeff n‖) := by
  obtain ⟨δ, hδ, hw⟩ := WeightFloor.exists_pos_le (w := w)
  apply ((lpOneAlg.summable_norm x.toCarrier).mul_left δ⁻¹).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  rw [norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight]
  change ‖x.coeff n‖ ≤ δ⁻¹ * (‖x.coeff n‖ * w n)
  rw [← mul_left_comm, ← div_eq_inv_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div hδ).mpr (hw n))

end Series
end RadiiPolynomial.Legendre
