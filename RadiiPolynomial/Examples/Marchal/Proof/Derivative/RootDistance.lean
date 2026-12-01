import RadiiPolynomial.Examples.Marchal.Proof.Derivative.BranchFromDefect

/-! The same validated coefficient equation gives a smaller verified
root error than the radius used for uniqueness. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

theorem norm_root_error
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10)
    (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6)) (h0 : validatedStep x=0) :
    ‖x-regeneratedCenter‖ ≤ 1/19500000 := by
  let c := regeneratedCenter
  let r : ℝ := 1/10^6
  let T : ClosedState→ClosedState := fun y => y-validatedStep y
  let DT : ClosedState→(ClosedState→L[ℝ] ClosedState) :=
    fun y => ContinuousLinearMap.id ℝ ClosedState-closedRealDerivative y
  have hZreal : ‖DT c‖ ≤ 7/10 := by
    unfold DT c
    rw [realDefect_eq]
    exact hZ
  have hY : ‖validatedStep c‖ ≤ 1/10^8 := by
    unfold c
    rw [validatedStep_center]
    exact literal_Y_state.le
  have hDT (y : ClosedState) (_hy : y∈ball c r) :
      HasFDerivWithinAt T (DT y) (ball c r) y :=
    (hasFDerivWithinAt_id y _).sub (closed_real_hasFDerivAt y).hasFDerivWithinAt
  have hBound (y : ClosedState) (hy : y∈ball c r) : ‖DT y‖ ≤ 161/200 := by
    have hDist : ‖y-c‖ ≤ r := by
      simpa only [mem_closedBall,dist_eq_norm] using ball_subset_closedBall hy
    have hc0 : ‖c-regeneratedCenter‖≤(1/10^6:ℝ) := by
      rw [show c=regeneratedCenter from rfl,sub_self,norm_zero]
      norm_num
    have hVar := closedRealCurvature y c hDist hc0
    have hSplit : DT y=DT c-(closedRealDerivative y-closedRealDerivative c) := by
      dsimp [DT]
      abel
    rw [hSplit]
    refine (norm_sub_le (DT c) (closedRealDerivative y-closedRealDerivative c)).trans ?_
    refine (add_le_add hZreal hVar).trans ?_
    have hD : ‖y-c‖≤(1/10^6:ℝ) := hDist
    linarith only [hD]
  have hc : c∈ball c r := mem_ball_self (by norm_num [r])
  have hLip : ‖T x-T c‖ ≤ (161/200:ℝ)*‖x-c‖ :=
    (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le hDT hBound hc hx
  have hYC : ‖T c-c‖ ≤ 1/10^8 := by simpa only [T,sub_sub_cancel_left,norm_neg] using hY
  have hFix : T x=x := by simp only [T,h0,sub_zero]
  have hSplit : x-c=(T x-T c)+(T c-c) := by rw [hFix]; abel
  have hclose : ‖x-c‖ ≤ (161/200:ℝ)*‖x-c‖+1/10^8 := by
    conv_lhs => rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add hLip hYC)
  change ‖x-c‖ ≤ 1/19500000
  linarith

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
