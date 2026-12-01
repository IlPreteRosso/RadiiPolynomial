import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail

/-! Bound the corrected infinite Fourier return at the finite residual,
with the head zeroed and the actual ten row labels. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial
open scoped BigOperators

set_option maxRecDepth 4096

def cachedTailTerm (k n a b : ℕ) (table : Array (ℤ×ℤ)) : ℚ :=
  let p := signedIndex k n a b
  if p.1.natAbs ≤ 70 then 0 else
    let z := table[address a b]!
    ((11/10:ℚ)^p.1.natAbs) * (z.1.natAbs+z.2.natAbs) / ((commonDenom:ℚ)*71)

def cachedTailRow (sizes : ℕ×ℕ) (table : Array (ℤ×ℤ)) : ℚ :=
  ∑ b ∈ Finset.range (2*sizes.2+1), ∑ a ∈ Finset.range (2*sizes.1+1),
    cachedTailTerm sizes.1 sizes.2 a b table

theorem rowTailCost_cached (j : Fin 10) :
    rowTailCost j = cachedTailRow rawDimensions[j.val]! allRaw[j.val]! := by
  unfold rowTailCost cachedTailRow
  rw [rawDimensions_at]
  dsimp
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  let k := (raw j).k
  let n := (raw j).n
  have ha' : a < 2*k+1 := Finset.mem_range.mp ha
  have hb' : b < 2*n+1 := Finset.mem_range.mp hb
  let p := signedIndex k n a b
  have hp : p.1.natAbs ≤ k ∧ p.2.natAbs ≤ n := by
    dsimp [p,signedIndex]
    omega
  have he : (p.1+k).toNat = a ∧ (p.2+n).toNat = b := by
    dsimp [p,signedIndex]
    omega
  change finiteTailCost j p = cachedTailTerm k n a b allRaw[j.val]!
  have hc : rawCoeff j p.1 p.2 = (allRaw[j.val]!)[address a b]! := by
    unfold rawCoeff
    rw [rawDimensions_at]
    change (if p.1.natAbs ≤ k ∧ p.2.natAbs ≤ n then _ else _) = _
    rw [ite_eq_left hp,he.1,he.2]
  simp only [finiteTailCost,cachedTailTerm,←show p=signedIndex k n a b from rfl,hc]

def cachedTailBudget : ℚ :=
  let sizes := rawDimensions
  let data := allRaw
  ∑ j : Fin 10, cachedTailRow sizes[j.val]! data[j.val]!

theorem cachedTailBudget_le : cachedTailBudget ≤ 639 / 10^15 := by native_decide

open scoped ENNReal

noncomputable section

theorem roundedTail_raw_norm : ‖actualTail rawAmbient‖ ≤ 639 / 10^15 := by
  unfold actualTail
  rw [_root_.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hb : (cachedTailBudget:ℝ) ≤ ((639 / 10^15:ℚ):ℝ) := Rat.cast_le.mpr cachedTailBudget_le
  push_cast at hb
  refine le_trans ?_ hb
  rw [show (cachedTailBudget:ℝ) = ∑ j : Fin 10, (rowTailCost (tailSwap j):ℝ) by
    unfold cachedTailBudget
    rw [Rat.cast_sum]
    simp only [rowTailCost_cached]
    exact (Equiv.sum_comp tailSwap _).symm]
  apply Finset.sum_le_sum
  intro j _
  unfold tailPart
  split_ifs
  · simp only [ContinuousLinearMap.comp_apply,injectL_norm]
    exact norm_tailDiag_rawApprox_le (tailSwap j)
  · simp only [_root_.zero_apply,norm_zero]
    unfold rowTailCost
    rw [rawDimensions_at]
    dsimp
    push_cast
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro a _
    unfold finiteTailCost
    split_ifs <;> positivity

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
