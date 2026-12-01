import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FiniteChart

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartProductRows

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleField

/-! The archived chart residual returns the complete signed Fourier
rows through the full degree-44 polynomial product. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head Finset
open RadiiPolynomial.Parameterization.HomologicalInverse

def wideMode (k : Fin 401) : ℤ := (k.val:ℤ)-200

def residualNumeratorRow (o : Label) (n : ℕ) (i : Fin 3) (k : Fin 401) : GI :=
  residual (center o) (chartData o) (productValues (chartData o) 2)
    (productValues (chartData o) 1) n i.val k

def residualStage (o : Label) (n : ℕ) : Stage chartNu :=
  WithLp.toLp 1 (fun i =>
    if n<45 then ∑ k : Fin 401,
      single (wideMode k) (((residualNumeratorRow o n i k:GI):ℂ)/((3*scale^2:ℕ):ℂ))
    else 0)

@[simp] private theorem wideMode_injective : Function.Injective wideMode := by
  intro k l h
  apply Fin.ext
  dsimp [wideMode] at h
  omega

theorem residualStage_coeff (o : Label) (n : ℕ) (i : Fin 3) (k : Fin 401) (hn : n<45) :
    coeff (residualStage o n) i (wideMode k)=
      ((residualNumeratorRow o n i k:GI):ℂ)/((3*scale^2:ℕ):ℂ) := by
  change toRealSeq (if n<45 then ∑ k : Fin 401, single (wideMode k)
    (((residualNumeratorRow o n i k:GI):ℂ)/((3*scale^2:ℕ):ℂ)) else (0:Layer chartNu)) (wideMode k)=_
  rw [ite_eq_left hn,toRealSeq_finset_sum]
  simp [toRealSeq_single,wideMode_injective.eq_iff]

def centerResidualCap (o : Label) (n : ℕ) : ℚ := (residualBudgets o)[n]?.getD 0

private theorem actual_residual_budget_index (o : Label) (n : Fin 45) :
    centerResidualCap o n.val =
      (∑ k : Fin 401, ∑ i : Fin 3,
        up (wideMode k)*exactCap (residualNumeratorRow o n.val i k):ℕ)/(3*massGrid*scale^2:ℕ) := by
  rw [centerResidualCap,residualBudgets]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact n.isLt),Array.getElem_ofFn,Option.getD_some]
  rfl

theorem residual_mass (o : Label) (n : ℕ) :
    ‖residualStage o n‖≤(centerResidualCap o n:ℝ) := by
  by_cases h : n<45
  · have hn : 0<(3*scale^2:ℕ) := by norm_num [scale]
    rw [stage_norm chartNu]
    calc
      _ ≤ ∑ i : Fin 3,∑ k : Fin 401,
        ((up (wideMode k)*exactCap (residualNumeratorRow o n i k):ℕ):ℝ)/
          ((massGrid*(3*scale^2):ℕ):ℝ) := by
        apply sum_le_sum
        intro i _
        change ‖if n<45 then ∑ k : Fin 401,
          (single (wideMode k) (((residualNumeratorRow o n i k:GI):ℂ)/((3*scale^2:ℕ):ℂ)):
            Layer chartNu) else 0‖ ≤ _
        rw [ite_eq_left h]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k _
        rw [norm_single,geomFiberZ_weight,mul_comm]
        exact productWeight_bound (by have hk:=k.isLt;unfold wideMode;omega) _ _ hn
      _ = _ := by
        rw [show centerResidualCap o n=centerResidualCap o (⟨n,h⟩:Fin 45).val from rfl,
          actual_residual_budget_index,Finset.sum_comm]
        simp only [←Finset.sum_div,←Nat.cast_sum,Rat.cast_div,Rat.cast_natCast]
        rw [show (massGrid*(3*scale^2):ℕ)=3*massGrid*scale^2 by ring]
  · have h0 : residualStage o n=0 := by
      unfold residualStage
      simp [h,Pi.zero_def]
    rw [h0,norm_zero]
    have h1 : (residualBudgets o)[n]?=none := Array.getElem?_eq_none
      (by simpa only [residualBudgets,Array.size_ofFn] using not_lt.mp h)
    rw [centerResidualCap,h1,Option.getD_none,Rat.cast_zero]

theorem residualNumerator_direct (o : Label) (n : ℕ) (i : Fin 3) (k : Fin 401) (hn : n<45) :
    residualNumeratorRow o n i k =
      (if n≤22 then baseNumerator (frequency (center o)) (exponent (center o))
        (chartData o) n i.val (wideMode k) else 0) +
      (if i=0 then 0 else if i=1 then
        3*directChartProduct (chartData o) 2 n (wideMode k)
        else -3*directChartProduct (chartData o) 1 n (wideMode k)) := by
  unfold residualNumeratorRow residual
  dsimp only
  have h2 := packed_projection_exact o (2:Fin 3) n k hn
  have h1 := packed_projection_exact o (1:Fin 3) n k hn
  simp only [show (2:Fin 3).val=2 from rfl,Fin.val_one] at h1 h2
  rw [h2,h1]
  fin_cases i <;> simp [wideMode]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
