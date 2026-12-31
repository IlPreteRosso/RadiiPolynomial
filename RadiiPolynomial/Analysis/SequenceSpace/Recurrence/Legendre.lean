import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basic
import Mathlib.Tactic.Ring
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Ultraspherical
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Algebra

/-!
# The parameter-one recurrence recovers the weighted real Gaunt product

The interval characters respect the generator row by Bonnet’s formula.
They therefore respect the product and separate all real Legendre series.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence

open RadiiPolynomial.WeightedBasis
open RadiiPolynomial.Legendre

variable {w : ℕ → ℝ} [PosWeight w] [GauntWeight w] [WeightFloor w]

private theorem bonnet_column (t : ℝ) (n : ℕ) :
    t * evalRecurrence t n =
      (1 - ultraspherical 1 n) * evalRecurrence t (n+1) +
        ultraspherical 1 n * evalRecurrence t (n-1) := by
  cases n with
  | zero => simp [ultraspherical, evalRecurrence]
  | succ n =>
    rw [evalRecurrence.eq_3]
    simp only [ultraspherical, Nat.cast_succ, Nat.succ_sub_one,
      ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul, Rat.cast_inv, Rat.cast_add,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    field_simp
    ring

/-- On real Legendre series the bounded product forced by the normalized
recurrence is the existing Gaunt multiplication, on all inputs. -/
theorem IsProduct.legendre_mul
    {B : Space w →L[ℝ] Space w →L[ℝ] Space w} (hB : IsProduct (ultraspherical 1) B)
    (x y : Series ℝ w) : B x.toCarrier y.toCarrier = (x * y).toCarrier := by
  let E := (Series.carrierIso (K := ℝ) (w := w)).symm.toContinuousLinearEquiv
  apply E.injective
  apply Series.evaluate_ext
  intro t ht
  let F := (Series.evaluate (K := ℝ) (w := w) t ht).toContinuousLinearMap.comp E.toContinuousLinearMap
  have reads (n) : F (atom w n) = evalRecurrence t n := by
    change Series.evaluate t ht (Series.atom n : Series ℝ w) = _
    rw [Series.evaluate_atom]
    rfl
  have hh (n) : 1 - ultraspherical 1 n ≠ 0 := by
    linarith [ultraspherical_le_half (d := 1) (by norm_num) n]
  change F (B x.toCarrier y.toCarrier) = Series.evaluate t ht (x * y)
  rw [map_mul]
  apply hB.map_mul_of_generator hh F (by rw [reads]; rfl) _ x.toCarrier y.toCarrier
  intro n
  rw [generatorColumn, map_add, map_smul, map_smul, reads, reads, reads, reads]
  exact (bonnet_column t n).symm

end RadiiPolynomial.Recurrence
