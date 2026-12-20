import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CenteredCertificate

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.LorenzEquation

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
noncomputable section

private theorem translate_quad {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : F) (L : E →L[ℂ] F)
    (Q : E →L[ℂ] E →L[ℂ] F) (x h : E) :
    quadMap c L Q (x+h) = quadMap (quadMap c L Q x) (quadDeriv L Q x) Q h := by
  simp only [quadMap,quadDeriv,map_add,add_apply,ContinuousLinearMap.flip_apply]
  abel

theorem returned_translation (o : Label)
    (hY : fullReturn o (lorenzRows o (centerState o)) = (dataFor o).returned)
    (hD : (fullReturn o).comp (quadDeriv (modeLinear+gaugeLinear o) quadratic (centerState o)) =
      correctionLinear o) (h : State) :
    fullReturn o (lorenzRows o (centerState o+h)) = correctionEquation o h := by
  have he := DFunLike.congr_fun hD h
  change fullReturn o ((quadDeriv _ _ _) h) = _ at he
  change fullReturn o (quadMap _ _ quadratic (centerState o+h)) = _
  rw [translate_quad]
  change fullReturn o (lorenzRows o (centerState o) +
    (quadDeriv _ quadratic (centerState o)) h + quadratic h h) = _
  rw [map_add,map_add,hY,he]
  rfl

theorem cycle_zero_of_column_identities (o : Label)
    (hY : fullReturn o (lorenzRows o (centerState o)) = (dataFor o).returned)
    (hD : (fullReturn o).comp (quadDeriv (modeLinear+gaugeLinear o) quadratic (centerState o)) =
      correctionLinear o) :
    ∃ x ∈ ball (centerState o) (correctionRadius o:ℝ), lorenzRows o x = 0 ∧
      ∀ y ∈ closedBall (centerState o) (correctionRadius o:ℝ), lorenzRows o y=0 → y=x := by
  obtain ⟨h,hh,hzero,hu⟩ := centered_zero o
  refine ⟨centerState o+h, ?_, ?_, ?_⟩
  · simpa [Metric.mem_ball,dist_eq_norm] using hh
  · have hinj : Function.Injective (fullReturn o) :=
      lpOneAlg.BlockReturn.blockCLM_injective_of_defect w weak cycleLayout (returnHead o)
        (tailCoefficient o) ⟨weakC o, cycle_htail o⟩
        (quadDeriv (modeLinear+gaugeLinear o) quadratic (centerState o)) (by
          change ‖ContinuousLinearMap.id ℂ State - (fullReturn o).comp _‖ < 1
          rw [hD, correctionLinear, sub_sub_cancel]
          exact (defect_norm o).trans_lt (by cases o <;> norm_num [nearThousand]))
    apply hinj
    rw [returned_translation o hY hD h,hzero,map_zero]
  · intro y hy he
    have hd : y-centerState o ∈ closedBall (0:State) (correctionRadius o:ℝ) := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    have hz : correctionEquation o (y-centerState o)=0 := by
      rw [← returned_translation o hY hD,add_sub_cancel,he,map_zero]
    have eq := hu _ hd hz
    rw [←eq,add_sub_cancel]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
