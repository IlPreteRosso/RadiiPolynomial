import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnDetection

/-! The weak Fourier equations on Taylor levels zero and one carry the cycle
and its Floquet mode. The two scalar equations fix phase and normal scale. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim

def linearMode (p : Slot) : Rows := match p with
  | .frequency | .rate => 0
  | .mode n j k => ∑ c : Fin 3, lpOneAlg.single (.mode n c k) ((linearEntry c j:ℂ)/6)

private theorem mode_single_bound (n : Fin 2) (c : Fin 3) (k : Int) (a : ℂ) :
    ‖(lpOneAlg.single (.mode n c k) a : Rows)‖ ≤ ‖a‖ * geom k := by
  rw [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact div_le_self (w_pos (.mode n c k)).le (one_le_degree _)

private theorem linear_atom_cost (p : Slot) :
    ‖linearMode p‖ ≤ 38 * FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  cases p with
  | frequency | rate => norm_num [linearMode,w]
  | mode n j k =>
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun c _ => mode_single_bound n c k ((linearEntry c j:ℂ)/6))).trans
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (w_pos (.mode n j k)).le
    fin_cases j <;> norm_num [Fin.sum_univ_three,linearEntry,norm_div]

def modeLinear : State →L[ℂ] Rows := lpOneAlg.liftCLM linearMode 38 linear_atom_cost

def markedCoeff (i : Nat) : State →L[ℂ] ℂ :=
  if h : i<dim then lpOneAlg.coeffCLM (slotOf ⟨i,h⟩) else 0

def observeGauge (g : Gauge) : State →L[ℂ] ℂ :=
  ((g.twice:ℂ)/2) • markedCoeff g.left +
    (((⟨g.twice.re,-g.twice.im⟩:GI):ℂ)/2) • markedCoeff g.right

def gaugeLinear (o : Label) : State →L[ℂ] Rows :=
  (observeGauge (gauges o)[0]!).smulRight (lpOneAlg.single .frequency (1:ℂ)) +
    (observeGauge (gauges o)[1]!).smulRight (lpOneAlg.single .rate (1:ℂ))

def gaugeConst (o : Label) : Rows :=
  lpOneAlg.single .frequency (-((gauges o)[0]!.target:ℂ)/(scale:ℂ)) +
    lpOneAlg.single .rate (-((gauges o)[1]!.target:ℂ)/(scale:ℂ))

def lorenzRows (o : Label) (x : State) : Rows := quadMap (gaugeConst o) (modeLinear + gaugeLinear o) quadratic x

theorem center_head_coeff (o : Label) (j : Fin dim) :
    lpOneAlg.toRealSeq (centerState o) (slotOf j) = (coord (center o) j.val:ℂ)/(scale:ℂ) := by
  change (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) (slotOf j)) _ = _
  simp only [centerState,map_sum,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,slot_inj.eq_iff]
  simp

theorem center_tail_coeff (o : Label) (p : Slot) (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (centerState o) p = 0 := by
  have hn (j : Fin dim) : p ≠ slotOf j := by rintro rfl;rw [index_slot] at hp;contradiction
  change (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) p) _ = _
  simp [centerState,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,hn]

theorem modeLinear_single (p : Slot) : modeLinear (lpOneAlg.single p 1) = linearMode p := by
  simp [modeLinear]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
