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
  have hY : ‖validatedStep regeneratedCenter‖ ≤ 1/10^8 := by
    rw [validatedStep_center]
    exact literal_Y_state.le
  have hZreal : ‖ContinuousLinearMap.id ℝ ClosedState - closedRealDerivative regeneratedCenter‖ ≤
      7/10 := by
    rwa [realDefect_eq]
  have hclose := norm_zero_sub_center_le_of_radial_derivative
    (G := validatedStep) (DG := closedRealDerivative) (c := regeneratedCenter)
    (r := 1/10^6) (Y := 1/10^8) (Z := 7/10) (K := 105000)
    (fun y _ => (closed_real_hasFDerivAt y).hasFDerivWithinAt) hY hZreal
    (fun y hy => closedRealCurvature y regeneratedCenter
      (by simpa only [mem_closedBall, dist_eq_norm] using ball_subset_closedBall hy)
      (by norm_num))
    hx h0 (by norm_num)
  exact hclose.trans (by norm_num)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
