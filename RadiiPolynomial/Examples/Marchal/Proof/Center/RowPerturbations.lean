import RadiiPolynomial.Examples.Marchal.Proof.Center.AnchorNorms

/-! Componentwise bounds for the paired literal and dyadic residuals. -/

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

theorem forceRow3 :
    PairBound (markedRows exactDelta 3) (markedRows roundedDelta 3) dY 546 506 := by
  exact force_budget norm_omega_le (centerPair 9) (reflectPair 9) (delayPair 1 3) (delayPair 2 3)
    (centerPair 1) (centerPair 3) (centerPair 7) (derivPair 6)

theorem forceRow4 :
    PairBound (markedRows exactDelta 4) (markedRows roundedDelta 4) dY 546 506 := by
  have h := force_budget norm_omega_le (centerPair 9) (reflectPair 9) (delayPair 1 4) (delayPair 2 4)
    (scalarPair (x := (0:Family)) (M := 3) (by simp)) (centerPair 4) ((centerPair 6).neg) (derivPair 7)
  convert h using 1 <;> unfold markedRows <;> simp <;> ring

theorem forceRow5 :
    PairBound (markedRows exactDelta 5) (markedRows roundedDelta 5) dY 546 506 := by
  have hz : PairBound (0:Family) 0 dY 3 1 := scalarPair (by simp)
  have h := force_budget norm_omega_le (centerPair 9) (reflectPair 9) (delayPair 1 5) (delayPair 2 5)
    hz hz hz (derivPair 8)
  simpa [markedRows] using h

private theorem anchor0_value (D : ℤ → Family →L[ℂ] Family) :
    markedRows D 0 = firstM.value := by
  simp only [markedRows,Matrix.cons_val_zero]

private theorem anchor1_value (D : ℤ → Family →L[ℂ] Family) :
    markedRows D 1 = meanM.value := by
  simp only [markedRows,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem anchor2_value (D : ℤ → Family →L[ℂ] Family) :
    markedRows D 2 = gammaM.value := by
  simp only [markedRows,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem anchorRow0 :
    PairBound (markedRows exactDelta 0) (markedRows roundedDelta 0) dY 4 0 := by
  rw [anchor0_value,anchor0_value]
  exact anchored_pair firstNorm

theorem anchorRow1 :
    PairBound (markedRows exactDelta 1) (markedRows roundedDelta 1) dY 3 0 := by
  rw [anchor1_value,anchor1_value]
  exact anchored_pair meanNorm

theorem anchorRow2 :
    PairBound (markedRows exactDelta 2) (markedRows roundedDelta 2) dY 1621 0 := by
  rw [anchor2_value,anchor2_value]
  exact anchored_pair gammaNorm

theorem kineRow6 :
    PairBound (markedRows exactDelta 6) (markedRows roundedDelta 6) dY 213 71 :=
  kinematics_budget (derivPair 3) (centerPair 6)

theorem kineRow7 :
    PairBound (markedRows exactDelta 7) (markedRows roundedDelta 7) dY 213 71 :=
  kinematics_budget (derivPair 4) (centerPair 7)

theorem kineRow8 :
    PairBound (markedRows exactDelta 8) (markedRows roundedDelta 8) dY 213 71 :=
  kinematics_budget (derivPair 5) (centerPair 8)

theorem distanceRow9 :
    PairBound (markedRows exactDelta 9) (markedRows roundedDelta 9) dY 5073 9143 :=
  distance_budget (centerPair 0) (centerPair 9)
    (delayPair 1 3) (delayPair 1 6) (delayPair 1 4) (delayPair 1 7)
    (delayPair 1 5) (delayPair 1 8) (derivPair 9) (centerPair 2)

end RadiiPolynomial.Examples.Marchal.Internal.Center
