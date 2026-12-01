import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel

noncomputable section
open ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def ratTailMass {n : ℕ} (W : Fin (n+1) → ℚ) : ℚ :=
  ∑ i, if i = (0 : Fin (n+1)) then 0 else 2*|W i|

theorem ratTailMass_cast {n : ℕ} (W : Fin (n+1) → ℚ) :
    (ratTailMass W : ℝ) = tailMass (fun i => (W i : ℝ)) := by
  unfold ratTailMass tailMass
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> push_cast <;> rfl

set_option maxRecDepth 12000 in
theorem gravity_tail_lower_rational :
    (3/5 : ℚ) < gravityTail 0 - ratTailMass gravityTail := by
  native_decide

theorem gravity_tail_positive :
    tailMass (fun i => (gravityTail i : ℝ)) < (gravityTail 0 : ℝ) := by
  have h : (3/5 : ℝ) < (gravityTail 0 : ℝ) - tailMass (fun i => (gravityTail i : ℝ)) := by
    rw [← ratTailMass_cast]
    have hc := (Rat.cast_lt (K := ℝ)).2 gravity_tail_lower_rational
    push_cast at hc
    exact hc
  linarith

theorem capillary_tail_positive :
    tailMass (fun i => (capillaryTail i : ℝ)) < (capillaryTail 0 : ℝ) := by
  have hzero (i : Fin 501) :
      (if i = (0 : Fin 501) then (0 : ℝ) else 2*|(capillaryTail i : ℝ)|) = 0 := by
    by_cases hi : i = 0
    · simp [hi]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [capillaryTail, hi, hn]
  rw [tailMass]
  simp only [hzero, Finset.sum_const_zero]
  have ht : capillaryTail (0 : Fin 501) = 1 := by rfl
  rw [ht, Rat.cast_one]
  exact zero_lt_one

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
