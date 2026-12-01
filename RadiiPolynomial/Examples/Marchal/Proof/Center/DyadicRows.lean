import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralRows
import RadiiPolynomial.Examples.Marchal.Proof.Center.RawChoice

/-! Relate the basic coefficient operations of the dyadic residual to
its checked packed model. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

set_option maxHeartbeats 1000000

private theorem scale_model_neg {r : Rect} (m : Model r) :
    (m.scale (-1)).value = -m.value := by
  rw [Model.value_scale,Int.cast_neg,Int.cast_one,map_neg,map_one,neg_one_mul]

private theorem scale_model_two {r : Rect} (m : Model r) :
    (m.scale 2).value = m.value+m.value := by
  rw [Model.value_scale,Int.cast_ofNat,map_ofNat,two_mul]

private theorem scale_model_neg_two {r : Rect} (m : Model r) :
    (m.scale (-2)).value = -(m.value+m.value) := by
  rw [Model.value_scale,Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat,neg_mul,two_mul]


private theorem cube_value {r : Rect} (m : Model r) : (cubeM m).value=m.value^3 := by
  change ((m.mul m).mul m).value=_
  rw [Model.value_mul (m.mul m) m,Model.value_mul m m]
  ring

private theorem square_value {r : Rect} (m : Model r) : (squareM m).value=m.value^2 := by
  change (m.mul m).value=_
  rw [Model.value_mul m m,pow_two]

private theorem gravity_value (j : ℕ) :
    (gravityM j).value = (xM 9).value^3 * roundedDelta 1 (xM j).value+
      (timeReflect (xM 9).value)^3 * roundedDelta 2 (xM j).value := by
  let c := cubeM (xM 9)
  let r := cubeM (reflectM 9)
  let d := deltaM 1 j
  let e := deltaM 2 j
  change ((c.mul d).add (r.mul e)).value = _
  rw [Model.value_add (c.mul d) (r.mul e),Model.value_mul c d,Model.value_mul r e]
  unfold c r d e
  rw [cube_value _,cube_value _,reflectM_value,deltaM_value,deltaM_value]

private theorem kinematics_value (j : ℕ) :
    (kinematicsM j).value = finiteDeriv (xM j).value-(xM (j+3)).value := by
  change ((derivM j).add ((xM (j+3)).scale (-1))).value = _
  rw [Model.value_add (derivM j) ((xM (j+3)).scale (-1)),scale_model_neg,derivM_value,
    sub_eq_add_neg]

private theorem distance_value :
    distanceM.value = (xM 9).value^3 *
      (roundedDelta 1 (xM 3).value*roundedDelta 1 (xM 6).value+
        roundedDelta 1 (xM 4).value*roundedDelta 1 (xM 7).value+
        (xM 0).value*(roundedDelta 1 (xM 5).value*roundedDelta 1 (xM 8).value))+
      finiteDeriv (xM 9).value+(xM 2).value := by
  let n := ((deltaM 1 3).mul (deltaM 1 6)).add ((deltaM 1 4).mul (deltaM 1 7))
  let m := (xM 0).mul ((deltaM 1 5).mul (deltaM 1 8))
  let c := (cubeM (xM 9)).mul (n.add m)
  change ((c.add (derivM 9)).add (xM 2)).value=_
  rw [Model.value_add (c.add (derivM 9)) (xM 2),Model.value_add c (derivM 9)]
  unfold c
  rw [Model.value_mul (cubeM (xM 9)) (n.add m),Model.value_add n m,cube_value,derivM_value]
  unfold n m
  rw [Model.value_add ((deltaM 1 3).mul (deltaM 1 6)) ((deltaM 1 4).mul (deltaM 1 7)),
    Model.value_mul (deltaM 1 3) (deltaM 1 6),Model.value_mul (deltaM 1 4) (deltaM 1 7),
    Model.value_mul (xM 0) ((deltaM 1 5).mul (deltaM 1 8)),Model.value_mul (deltaM 1 5) (deltaM 1 8)]
  simp only [deltaM_value]

set_option maxRecDepth 4096

private theorem roundedRow3 : markedRows roundedDelta 3 = rawApprox 3 := by
  let g := (gravityM 3).add (derivM 6)
  let b := ((squareM omegaM).mul (xM 3)).scale (-1)
  let a := ((omegaM.mul (xM 7)).scale 2)
  rw [rawApprox,rawM_force (3:Fin 10) (by decide) (by decide),
    show (↑(3:Fin 10):ℕ)=3 from rfl,forceM_three 3 rfl]
  change _ = ((xM 1).add ((g.add b).add a)).value
  rw [Model.value_add (xM 1) ((g.add b).add a),Model.value_add (g.add b) a,Model.value_add g b]
  unfold g b a
  rw [Model.value_add (gravityM 3) (derivM 6),gravity_value,derivM_value,scale_model_neg,scale_model_two,
    Model.value_mul (squareM omegaM) (xM 3),square_value,Model.value_mul omegaM (xM 7),omegaM_value]
  let θ := RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  change (xM 1).value-θ^2*(xM 3).value + (θ*(xM 7).value+θ*(xM 7).value) +
    (((xM 9).value^3*roundedDelta 1 (xM 3).value +
      (timeReflect (xM 9).value)^3*roundedDelta 2 (xM 3).value)+finiteDeriv (xM 6).value) = _
  ring

private theorem roundedRow4 : markedRows roundedDelta 4 = rawApprox 4 := by
  let g := (gravityM 4).add (derivM 7)
  let b := ((squareM omegaM).mul (xM 4)).scale (-1)
  let a := ((omegaM.mul (xM 6)).scale (-2))
  rw [rawApprox,rawM_force (4:Fin 10) (by decide) (by decide),
    show (↑(4:Fin 10):ℕ)=4 from rfl,forceM_four 4 (by decide) rfl]
  change _ = ((g.add b).add a).value
  rw [Model.value_add (g.add b) a,Model.value_add g b]
  unfold g b a
  rw [Model.value_add (gravityM 4) (derivM 7),gravity_value,derivM_value,scale_model_neg,scale_model_neg_two,
    Model.value_mul (squareM omegaM) (xM 4),square_value,Model.value_mul omegaM (xM 6),omegaM_value]
  let θ := RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  change -(θ^2*(xM 4).value)-(θ*(xM 6).value+θ*(xM 6).value) +
    (((xM 9).value^3*roundedDelta 1 (xM 4).value +
      (timeReflect (xM 9).value)^3*roundedDelta 2 (xM 4).value)+finiteDeriv (xM 7).value) = _
  ring

private theorem roundedRow5 : markedRows roundedDelta 5 = rawApprox 5 := by
  rw [rawApprox,rawM_force (5:Fin 10) (by decide) (by decide),
    show (↑(5:Fin 10):ℕ)=5 from rfl,forceM_other 5 (by decide) (by decide)]
  change _ = ((gravityM 5).add (derivM 8)).value
  rw [Model.value_add (gravityM 5) (derivM 8),gravity_value,derivM_value]
  rfl

private theorem roundedRow6 : markedRows roundedDelta 6 = rawApprox 6 := by
  rw [rawApprox,rawM_kinematics (6:Fin 10) (by decide) (by decide) (by decide)]
  change _ = (kinematicsM 3).value
  rw [kinematics_value]
  rfl

private theorem roundedRow7 : markedRows roundedDelta 7 = rawApprox 7 := by
  rw [rawApprox,rawM_kinematics (7:Fin 10) (by decide) (by decide) (by decide)]
  change _ = (kinematicsM 4).value
  rw [kinematics_value]
  rfl

private theorem roundedRow8 : markedRows roundedDelta 8 = rawApprox 8 := by
  rw [rawApprox,rawM_kinematics (8:Fin 10) (by decide) (by decide) (by decide)]
  change _ = (kinematicsM 5).value
  rw [kinematics_value]
  rfl

private theorem roundedRow9 : markedRows roundedDelta 9 = rawApprox 9 := by
  rw [rawApprox,rawM_distance (9:Fin 10) (by decide) (by decide) (by decide)]
  rw [distance_value]
  rfl

theorem roundedRow_eq (j : Fin 10) : markedRows roundedDelta j = rawApprox j := by
  fin_cases j
  · exact (rawM_first (0:Fin 10) (by decide) rfl).symm
  · exact (rawM_mean (1:Fin 10) (by decide) (by decide) rfl).symm
  · exact (rawM_gamma (2:Fin 10) (by decide) (by decide) (by decide)).symm
  · exact roundedRow3
  · exact roundedRow4
  · exact roundedRow5
  · exact roundedRow6
  · exact roundedRow7
  · exact roundedRow8
  · exact roundedRow9

theorem roundedRows_eq : dyadicAmbient = rawAmbient := by
  exact congrArg (WithLp.toLp 1) (funext roundedRow_eq)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
