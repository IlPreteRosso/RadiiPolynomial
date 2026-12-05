import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Finite synthesis from marked atoms

The data are a finite set of indices and one rational coefficient per index.
Synthesis is a real linear combination in the target. It does not assume a
multiplication on indices. For a given product table, its atom equations yield
the finite product equation without re-proving distributivity in each model.
-/

namespace RadiiPolynomial.FiniteSynthesis

open scoped BigOperators

variable {I : Type*} {A : Type*}

/-- The weighted rational mass over the stored coefficient set. -/
def mass (s : Finset I) (w c : I → ℚ) : ℚ :=
  ∑ i ∈ s, |c i| * w i

section Linear

variable [AddCommGroup A] [Module ℝ A]

/-- Synthesize a finite rational coefficient family in a real module. -/
def eval (atom : I → A) (s : Finset I) (c : I → ℚ) : A :=
  ∑ i ∈ s, (c i : ℝ) • atom i

theorem eval_mono (atom : I → A) {s t : Finset I} (hst : s ⊆ t) (c : I → ℚ)
    (hc : ∀ i ∈ t, i ∉ s → c i = 0) : eval atom s c = eval atom t c := by
  apply Finset.sum_subset hst
  intro i hit his
  simp [hc i hit his]

theorem eval_sub (atom : I → A) (s : Finset I) (a b : I → ℚ) :
    eval atom s (fun i => a i - b i) = eval atom s a - eval atom s b := by
  simp only [eval, Rat.cast_sub, sub_smul, Finset.sum_sub_distrib]

theorem eval_smul (atom : I → A) (s : Finset I) (q : ℚ) (c : I → ℚ) :
    eval atom s (fun i => q * c i) = (q : ℝ) • eval atom s c := by
  simp only [eval, Rat.cast_mul, mul_smul, Finset.smul_sum]

/-- Kronecker readback: a coordinate that separates the atoms reads the stored
coefficient, or zero outside the stored set. -/
theorem coord_eval [DecidableEq I] (atom : I → A) (coord : I → A →ₗ[ℝ] ℝ)
    (hcoord : ∀ i j, coord j (atom i) = if i = j then 1 else 0)
    (s : Finset I) (c : I → ℚ) (j : I) :
    coord j (eval atom s c) = if j ∈ s then (c j : ℝ) else 0 := by
  simp [eval, hcoord, mul_ite]

end Linear

section Norm

variable [SeminormedAddCommGroup A] [NormedSpace ℝ A]

/-- Atom bounds give a sound mass bound, even when the marks overlap. -/
theorem norm_eval_le (atom : I → A) (s : Finset I) (w c : I → ℚ)
    (h : ∀ i ∈ s, ‖atom i‖ ≤ (w i : ℝ)) : ‖eval atom s c‖ ≤ (mass s w c : ℝ) := by
  rw [eval, mass, Rat.cast_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
    rw [norm_smul, Real.norm_eq_abs, Rat.cast_mul, Rat.cast_abs]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _))

/-- Exact mass when the target norm is the weighted coordinate sum and
the marks are its coordinate atoms. -/
theorem norm_eval_eq [DecidableEq I] (atom : I → A) (coord : I → A →ₗ[ℝ] ℝ)
    (hcoord : ∀ i j, coord j (atom i) = if i = j then 1 else 0)
    (s : Finset I) (w c : I → ℚ)
    (hnorm : ‖eval atom s c‖ = ∑' i, ‖coord i (eval atom s c)‖ * (w i : ℝ)) :
    ‖eval atom s c‖ = (mass s w c : ℝ) := by
  rw [hnorm, tsum_eq_sum (s := s), mass, Rat.cast_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [coord_eval atom coord hcoord, ite_eq_left hi, Real.norm_eq_abs, Rat.cast_mul, Rat.cast_abs]
  · intro i hi
    rw [coord_eval atom coord hcoord, ite_eq_right hi, norm_zero, zero_mul]

end Norm

/-- Finite bilinear interpretation of an atom table. The output set must
account for the entire atom product. This rules out unproved truncation. -/
theorem eval_product [Ring A] [Algebra ℝ A] (atom : I → A) (s t u : Finset I)
    (a b : I → ℚ) (column : I → I → I → ℚ)
    (hcolumn : ∀ i ∈ s, ∀ j ∈ t, atom i * atom j = eval atom u (column i j)) :
    eval atom u (fun k => ∑ i ∈ s, ∑ j ∈ t, (a i * b j) * column i j k) =
      eval atom s a * eval atom t b := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, ((a i : ℝ) * (b j : ℝ)) • eval atom u (column i j) := by
      simp only [eval, Rat.cast_sum, Rat.cast_mul, Finset.sum_smul,
        Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    _ = eval atom s a * eval atom t b := by
      rw [eval, eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, hcolumn i hi j hj]

end RadiiPolynomial.FiniteSynthesis
