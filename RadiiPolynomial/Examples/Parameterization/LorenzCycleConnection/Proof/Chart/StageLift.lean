import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalTail

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RealCycles

import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.SymbolAction

/-! The level-zero and level-one slices of the actual periodic/Floquet
coefficient state in the original weighted sum norm. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Parameterization.HomologicalInverse
open scoped ENNReal ComplexConjugate

def chartNu : PosReal := ⟨103/100, by norm_num⟩

instance chartNu_ge : Fact (1≤(chartNu:ℝ)) := ⟨by change (1:ℝ)≤103/100; norm_num⟩

private theorem slice_injective (n : Fin 2) (i : Fin 3) :
    Function.Injective (fun k : ℤ => Slot.mode n i k) := by
  intro k q h
  cases h
  rfl

private theorem component_membership (x : State) (n : Fin 2) (i : Fin 3) :
    WeightedLp.MemL1v (fun k : ℤ => (chartNu:ℝ)^k.natAbs)
      (fun k => toRealSeq x (.mode n i k)) := by
  have h := (summable_norm x).comp_injective (slice_injective n i)
  refine h.congr (fun k => ?_)
  rw [Function.comp_apply,norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
  rfl

def layerSlice (x : State) (n : Fin 2) : Stage chartNu :=
  WithLp.toLp 1 (fun i => WeightedLp.ofRaw (fun k => toRealSeq x (.mode n i k))
    (component_membership x n i))

@[simp] theorem coeff_layerSlice (x : State) (n : Fin 2) (i : Fin 3) (k : ℤ) :
    coeff (layerSlice x n) i k = toRealSeq x (.mode n i k) := rfl

private theorem slice_pair_injective (n : Fin 2) :
    Function.Injective (fun p : Fin 3×ℤ => Slot.mode n p.1 p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  cases h
  rfl

theorem norm_layerSlice (x : State) (n : Fin 2) : ‖layerSlice x n‖≤‖x‖ := by
  let p : Fin 3×ℤ→Slot := fun q => .mode n q.1 q.2
  have hp : Function.Injective p := slice_pair_injective n
  have hs : Summable (fun q : Fin 3×ℤ => ‖x (p q)‖) := (summable_norm x).comp_injective hp
  have he : ‖layerSlice x n‖=∑' q : Fin 3×ℤ, ‖x (p q)‖ := by
    rw [hs.tsum_prod,tsum_fintype,stage_norm]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_eq_tsum]
    apply tsum_congr
    intro k
    rw [norm_eq_abs_toReal_mul_weight,norm_eq_abs_toReal_mul_weight,geomFiberZ_weight,
      WeightedScalar.fiberTrivialization_weight]
    change ‖coeff (layerSlice x n) i k‖*(chartNu:ℝ)^k.natAbs =
      ‖toRealSeq x (.mode n i k)‖ * w (.mode n i k)
    rw [coeff_layerSlice]
    rfl
  rw [he,norm_eq_tsum]
  exact hs.tsum_le_tsum_of_inj p hp (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (summable_norm x)

theorem layer_sub (x y : State) (n : Fin 2) : layerSlice (x-y) n=layerSlice x n-layerSlice y n := by
  apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3 => Layer chartNu)).injective
  funext i
  apply ext_toRealSeq
  funext k
  change coeff (layerSlice (x-y) n) i k =
    toRealSeq ((layerSlice x n) i-(layerSlice y n) i) k
  rw [coeff_layerSlice,toRealSeq_sub,Pi.sub_apply,toRealSeq_sub,Pi.sub_apply]
  rfl

theorem slice_error_le (x y : State) (n : Fin 2) :
    ‖layerSlice x n-layerSlice y n‖ ≤ ‖x-y‖ := by
  rw [←layer_sub]
  exact norm_layerSlice (x-y) n

theorem slice_symmetry {x : State} (hx : mirrorX x=x) (n : Fin 2) (i : Fin 3) (k : ℤ) :
    coeff (layerSlice x n) i (-k)=conj (coeff (layerSlice x n) i k) := by
  rw [coeff_layerSlice,coeff_layerSlice,←hx,mirror_at w w_reflect]
  simp [reflSlot,hx]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
