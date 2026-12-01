import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowBound
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.BoundaryReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityBudget
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryBudget

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

/-- Exactly one raw input at zero, and the two reflected input copies
at every positive mode. The zero column carries twice the normalized
square mass. -/
def boundaryColumnWeight (j : ℕ) : ℕ := if j=0 then 2 else 1

def qpFiniteMassSq (w : WaveCase) : ℝ :=
  ∑ j : Fin (w.data.order+1), (boundaryColumnWeight j.val:ℝ) *
    ∑ i : Fin (2*w.data.order), (boundaryValue w (w.data.order+1+i.val) j.val)^2

theorem qpFiniteMassSq_grid_bound (w : WaveCase) :
    qpFiniteMassSq w ≤ (boundaryBlock w 0 (w.data.order+1):ℝ)/(symbolGrid:ℝ)^2 := by
  let G := (symbolGrid:ℝ)
  let Q := fun (i : Fin (2*w.data.order)) (j : Fin (w.data.order+1)) =>
    (highRowCeil (tailPacket w) (w.data.order+1+i.val) j.val:ℝ)^2
  have hRow (i : Fin (2*w.data.order)) (j : Fin (w.data.order+1)) :
      boundaryValue w (w.data.order+1+i.val) j.val ^ 2 ≤ Q i j / G^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (highRowCeil_sound w (w.data.order+1+i.val) j) 2
    simpa only [sq_abs, div_pow, Q, G] using h
  unfold qpFiniteMassSq
  calc
    _ ≤ ∑ j : Fin (w.data.order+1), (boundaryColumnWeight j.val:ℝ) *
        ∑ i : Fin (2*w.data.order), Q i j/G^2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hRow i j) (by positivity)
    _ = _ := by
      have hCast : (boundaryBlock w 0 (w.data.order+1):ℝ) =
          ∑ j : Fin (w.data.order+1), (boundaryColumnWeight j.val:ℝ) *
            ∑ i : Fin (2*w.data.order), Q i j := by
        rw [boundaryBlock_read]
        unfold boundaryColumnWeight Q
        push_cast
        rfl
      rw [hCast]
      simp only [Finset.sum_div, mul_div_assoc, G]

def qpNumerator : WaveCase → ℕ
  | .gravityCase => 183
  | .capillaryCase => 284

theorem qpBoundary_checked (w : WaveCase) :
    boundaryBlock w 0 (w.data.order+1)*10000^2 ≤ qpNumerator w^2*symbolGrid.toNat^2 := by
  cases w with
  | gravityCase =>
    rw [← Nat.succ_eq_add_one]
    exact gravity_boundary_native
  | capillaryCase =>
    rw [← Nat.succ_eq_add_one]
    exact capillary_boundary_native

private theorem compare_integer_grid (B K g : ℕ) (hg : 0 < g)
    (h : B*10000^2 ≤ K^2*g^2) :
    (B:ℝ)/(g:ℝ)^2 ≤ ((K:ℝ)/10000)^2 := by
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 hg) 2) (by norm_num)).2
  exact_mod_cast h

/-- Full weighted Frobenius budget for the actual head-input,
high-output signed boundary grid. The finite output offsets represent
the (2N) rows from (N+1) through (3N). -/
theorem qpFiniteMassSq_bound (w : WaveCase) :
    qpFiniteMassSq w ≤ (qpCap w : ℝ)^2 := by
  have hcap : (qpCap w:ℝ)= (qpNumerator w:ℝ)/10000 := by
    cases w <;> norm_num [qpCap,qpNumerator]
  refine (qpFiniteMassSq_grid_bound w).trans ?_
  rw [hcap,← symbolGrid_cast]
  exact compare_integer_grid _ _ _ symbolGrid_nat_pos (qpBoundary_checked w)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
