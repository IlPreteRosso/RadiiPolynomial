import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralRows

/-! Bounds for the three exact anchor rows. -/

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

theorem anchored_pair {x : Family} {M : ℝ} (h : ‖x‖≤M) : PairBound x x dY M 0 :=
  ⟨h,h,by simp⟩

theorem firstNorm : ‖firstM.value‖ ≤ 4 := by
  rw [firstM_value]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [(norm_atTimeZero_le (regenerated 5)).trans (norm_regenerated_le_three 5)]

theorem meanNorm : ‖meanM.value‖ ≤ 3 := by
  rw [meanM_value]
  exact (norm_mean_le _).trans (norm_regenerated_le_three _)

theorem gammaNorm : ‖gammaM.value‖ ≤ 1621 := by
  rw [gammaM_value]
  have hD (i : Fin 10) : ‖delta 1 (regenerated i)‖≤6 := by
    rw [← exactDelta_one]
    exact (delayPair 1 i).left
  have hd (i : Fin 10) :
      PairBound (delta 1 (regenerated i)) (delta 1 (regenerated i)) dY 6 2 :=
    ⟨hD i,hD i,by simpa using mul_nonneg (by norm_num:(0:ℝ)≤2) dY_nonneg⟩
  let u := (regenerated 9)^2*((delta 1 (regenerated 3))^2+(delta 1 (regenerated 4))^2+
      regenerated 0*(delta 1 (regenerated 5))^2)
  have hPow : ‖u‖≤1620 := by
    have hh := ((centerPair 9).mul (centerPair 9)).mul
      ((((hd 3).mul (hd 3)).add ((hd 4).mul (hd 4))).add
        ((centerPair 0).mul ((hd 5).mul (hd 5))))
    simpa only [u,pow_two,show (3:ℝ)*3*(6*6+6*6+3*(6*6))=1620 by norm_num] using hh.left
  calc
    _ ≤ ‖atTimeZero u‖+‖(1:Family)‖ := norm_sub_le _ _
    _ ≤ 1620+1 := add_le_add ((norm_atTimeZero_le u).trans hPow) (by simp)
    _ = _ := by norm_num

end RadiiPolynomial.Examples.Marchal.Internal.Center
