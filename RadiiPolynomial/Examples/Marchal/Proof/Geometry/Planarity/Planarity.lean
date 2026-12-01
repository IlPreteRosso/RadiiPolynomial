import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.PlanarCentreBounds
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.FibreReturn
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRealFamily
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FullPhysicalBranch

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Parameter angle zero is the zero angular-frequency endpoint. -/
theorem zero_frequency_parameter : partialEval 0 RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=0 := by
  rw [partialEval_omega_value]
  simp

/-- The reflected raw zero stays in the fibre uniqueness ball, despite the
small nonzero reflected lanes of the nominal centre. -/
theorem zero_frequency_fixed (x : ClosedState)
    (hErr : ‖x-regeneratedCenter‖ ≤ (1/19500000:ℝ))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    planarFlip (fibrePoint 0 x.val)=fibrePoint 0 x.val := by
  let y := fibrePoint 0 x.val
  let c := fibrePoint 0 regeneratedCenter.val
  have hy := fibrePoint_marks 0 x
  have hz := planarFlip_marks hy
  have hYle : ‖y-c‖ ≤ (1/19500000:ℝ) := by
    dsimp only [y,c]
    rw [←fibrePoint_sub]
    exact (norm_fibrePoint_le 0 (x.val-regeneratedCenter.val)).trans hErr
  have hY : ‖y-c‖ < (1/10^6:ℝ) := hYle.trans_lt (by norm_num)
  have hZ : ‖planarFlip y-c‖ < (1/10^6:ℝ) := by
    calc
      _ = ‖(planarFlip y-planarFlip c)+(planarFlip c-c)‖ := by congr 1; abel
      _ ≤ ‖planarFlip y-planarFlip c‖+‖planarFlip c-c‖ := norm_add_le _ _
      _ < (1/19500000:ℝ)+(1/10^15:ℝ) :=
        add_lt_add_of_le_of_lt (by rw [norm_planarFlip_sub]; exact hYle)
          planar_centre_reflection_bound
      _ < _ := by norm_num
  have hrawY : ∀ j k, fibreRaw 0 y j k=0 := global_raw_fibre_zero 0 x hRaw
  have hrawZ := planarFlip_raw_zero hrawY
  have hretY := fibre_raw_zero_return 0 y hy hrawY
  have hretZ := fibre_raw_zero_return 0 (planarFlip y) hz hrawZ
  exact (fibre_point_contraction 0 y (planarFlip y) hy hz hY hZ hretY hretZ).symm

theorem zero_frequency_planarity (x : ClosedState)
    (hErr : ‖x-regeneratedCenter‖ ≤ (1/19500000:ℝ))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    (fibrePoint 0 x.val) 1=0 ∧ (fibrePoint 0 x.val) 3=0 ∧ (fibrePoint 0 x.val) 6=0 :=
  planarFlip_fixed_zero (zero_frequency_fixed x hErr hRaw)

theorem zero_frequency_physical_lanes (x : ClosedState)
    (hErr : ‖x-regeneratedCenter‖ ≤ (1/19500000:ℝ))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) (t : ℝ) :
    scalarRealization 0 t (x.val 3)=0 ∧ scalarRealization 0 t (x.val 6)=0 := by
  have h := zero_frequency_planarity x hErr hRaw
  have eval (j : Fin 10) (hj : (fibrePoint 0 x.val) j=0) :
      scalarRealization 0 t (x.val j)=0 := by
    rw [←scalar_fibre_read x 0 t j,hj,map_zero]
  exact ⟨eval 3 h.2.1,eval 6 h.2.2⟩

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
