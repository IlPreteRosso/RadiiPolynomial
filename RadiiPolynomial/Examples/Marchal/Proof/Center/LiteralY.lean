import RadiiPolynomial.Examples.Marchal.Proof.Center.RowPerturbations
import RadiiPolynomial.Examples.Marchal.Proof.Center.DyadicRows
import RadiiPolynomial.Examples.Marchal.Proof.Center.RoundedY
import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturn

/-! The Y bound for the literal Marchal residual and the archived exact
inverse head with the correctly reordered tail, at the regenerated centre. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix BigOperators

set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

local instance : NormalizedWeight (prodWeight timeWeight parameterWeight) where
  weight_zero := by simp [prodWeight,timeWeight,parameterWeight,unitWeight]

set_option maxHeartbeats 200000


private theorem sumTen {R : Type*} [AddCommMonoid R] (f : Fin 10 → R) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

private theorem literalDiff_coord (i : Fin 10) :
    (literalAmbient-dyadicAmbient).ofLp i =
      markedRows exactDelta i - markedRows roundedDelta i := rfl

private theorem dyadic_coord (i : Fin 10) :
    dyadicAmbient.ofLp i = markedRows roundedDelta i := rfl

theorem norm_literal_sub_rounded :
    ‖literalAmbient-rawAmbient‖ ≤ 14000*dY := by
  rw [← roundedRows_eq,sumNorm,sumTen]
  simp only [literalDiff_coord]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (anchorRow0.diff) anchorRow1.diff) anchorRow2.diff) forceRow3.diff) forceRow4.diff) forceRow5.diff) kineRow6.diff) kineRow7.diff) kineRow8.diff) distanceRow9.diff).trans (by norm_num [dY])

theorem norm_rawAmbient_le : ‖rawAmbient‖ ≤ 9000 := by
  rw [← roundedRows_eq,sumNorm,sumTen]
  simp only [dyadic_coord]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (anchorRow0.right) anchorRow1.right) anchorRow2.right) forceRow3.right) forceRow4.right) forceRow5.right) kineRow6.right) kineRow7.right) kineRow8.right) distanceRow9.right).trans (by norm_num)

theorem literal_Y : ‖sourceReturn literalAmbient‖ < 1/10^8 :=
  restore_Y sourceReturn roundedReturn literalAmbient rawAmbient norm_sourceReturn_le
    norm_sourceReturn_sub_le norm_literal_sub_rounded norm_rawAmbient_le rounded_Y

end RadiiPolynomial.Examples.Marchal.Internal.Center
