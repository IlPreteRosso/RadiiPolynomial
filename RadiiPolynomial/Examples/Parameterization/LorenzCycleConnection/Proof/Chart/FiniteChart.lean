import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalPerturbation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NormMeasures

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

/-! Exact finite Gaussian dyadic Taylor layers with their explicit
weighted norm and Euler derivative bounds. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset
open RadiiPolynomial.Parameterization.HomologicalInverse

def fourierMode (k : Width) : ℤ := (k.val:ℤ)-100

private theorem fourierMode_range (p : Width) : (fourierMode p).natAbs≤100 := by
  have hp := p.isLt
  unfold fourierMode
  omega

private theorem fourierMode_injective : Function.Injective fourierMode := by
  intro p q h
  apply Fin.ext
  unfold fourierMode at h
  omega

private def asFourier (z : ℤ→ℂ) : Layer chartNu :=
  ∑ p : Width, single (fourierMode p) (z (fourierMode p))

private theorem asFourier_coeff (z : ℤ→ℂ) (k : ℤ) :
    toRealSeq (asFourier z) k=if k.natAbs≤100 then z k else 0 := by
  by_cases h : k.natAbs≤100
  · let q : Width := ⟨(k+100).toNat,by omega⟩
    have hq : fourierMode q=k := by dsimp [fourierMode,q];omega
    rw [ite_eq_left h,←hq,asFourier,toRealSeq_finset_sum]
    simp [toRealSeq_single,fourierMode_injective.eq_iff]
  · rw [ite_eq_right h,asFourier,toRealSeq_finset_sum]
    apply sum_eq_zero
    intro q _
    have hq : k≠fourierMode q := by intro e;rw [e] at h;exact h (fourierMode_range _)
    simp [toRealSeq_single,hq]

def approximate (o : Label) (n : ℕ) : Stage chartNu :=
  WithLp.toLp 1 fun j => asFourier fun k => ((approx (chartData o) n j.val k:GI):ℂ)/(scale:ℂ)

def approximateEuler (o : Label) (n : ℕ) : Stage chartNu :=
  WithLp.toLp 1 fun j => asFourier fun k => Complex.I*(k:ℂ)*
    (((approx (chartData o) n j.val k:GI):ℂ)/(scale:ℂ))

theorem approximate_rows (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) :
    coeff (approximate o n) i k=((approx (chartData o) n i.val k:GI):ℂ)/(scale:ℂ) := by
  change toRealSeq (asFourier _) k=_
  rw [asFourier_coeff]
  by_cases h : k.natAbs≤100
  · rw [ite_eq_left h]
  · simp [h,approx]

theorem approximateEuler_rows (o : Label) (n : ℕ) :
    CoeffDerivative chartNu (approximate o n) (approximateEuler o n) := by
  intro i k
  change toRealSeq (asFourier _) k=_
  rw [asFourier_coeff,approximate_rows]
  by_cases h : k.natAbs≤100
  · rw [ite_eq_left h]
  · simp [h,approx]

def capMass (o : Label) (p n : ℕ) : ℚ := (masses o p)[n]?.getD 0

-- The fit into the closed degree-22 expansion is checked at the import
-- boundary, against the very same first two cycle rows.
theorem center_chart_size : ∀ o : Label, (chartData o).size=23*603 := by
  intro o
  cases o <;> native_decide

theorem imported_lead_rows : ∀ (o : Label) (n : Fin 2) (i : Fin 3) (k : Width),
    approx (chartData o) n.val i.val (fourierMode k)=
      fieldAt (center o) n.val i.val (fourierMode k) := by
  intro o
  cases o <;> native_decide

theorem approximate_above_degree (o : Label) {n : ℕ} (hn : 22<n) :
    approximate o n=0 := by
  apply stage_ext
  intro i k
  rw [approximate_rows]
  change _ = toRealSeq ((0:Stage chartNu) i) k
  rw [PiLp.zero_apply,toRealSeq_zero,Pi.zero_apply]
  have h : (chartData o)[n*603+key i.val (k+100).toNat]?.getD 0 = 0 := by
    rw [Array.getElem?_eq_none,Option.getD_none]
    rw [center_chart_size]
    omega
  by_cases hk : k.natAbs≤100 <;> simp [approx,hk,h]

private theorem cap_index (o : Label) :
    ∀ (r : Fin 2) (n : Fin 23),
      capMass o r.val n.val =
        ((∑ k : Width, ∑ i : Fin 3,
          up ((k.val:ℤ)-100)*(((k.val:ℤ)-100).natAbs)^r.val*
            exactCap (approx (chartData o) n.val i.val ((k.val:ℤ)-100)):ℕ):ℚ) /
            (massGrid*scale:ℕ) := by
  cases o <;> native_decide

private theorem finite_approximate_norm (o : Label) (n : Fin 23) :
    ‖approximate o n.val‖≤(capMass o 0 n.val:ℝ) := by
  have hm : 0 < 3*scale := by norm_num [scale]
  have hm' : 0<scale := by norm_num [scale]
  rw [stage_norm]
  calc
    _ ≤ ∑ i : Fin 3, ∑ k : Width, ((up (fourierMode k)*
        exactCap (approx (chartData o) n.val i.val (fourierMode k)):ℕ):ℝ)/
        ((massGrid*scale:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖∑ k : Width, (single (fourierMode k)
        (((approx (chartData o) n.val i.val (fourierMode k):GI):ℂ)/(scale:ℂ)) : Layer chartNu)‖≤_
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_single,geomFiberZ_weight,mul_comm]
      exact productWeight_bound ((fourierMode_range k).trans (by decide)) _ _ hm'
    _ = _ := by
      rw [Finset.sum_comm]
      rw [show capMass o 0 n.val=capMass o (0:Fin 2).val n.val from rfl, cap_index,
        Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
      simp only [Fin.val_zero,pow_zero,mul_one]
      simp only [fourierMode,←Finset.sum_div,←Nat.cast_sum]

theorem approximate_mass (o : Label) (n : ℕ) :
    ‖approximate o n‖≤(capMass o 0 n:ℝ) := by
  by_cases hn : n<23
  · exact finite_approximate_norm o ⟨n,hn⟩
  · rw [approximate_above_degree o (by omega),norm_zero]
    have hu : (masses o 0)[n]?=none := Array.getElem?_eq_none
      (by simpa only [masses,Array.size_ofFn] using not_lt.mp hn)
    rw [capMass,hu,Option.getD_none,Rat.cast_zero]

theorem approximateEuler_mass (o : Label) (n : ℕ) :
    ‖approximateEuler o n‖≤(capMass o 1 n:ℝ) := by
  by_cases hn : n<23
  · let m : Fin 23 := ⟨n,hn⟩
    have hs : 0<scale := by norm_num [scale]
    rw [stage_norm chartNu]
    calc
      _ ≤ ∑ i : Fin 3,∑ k : Width,
        ((up (fourierMode k)*(fourierMode k).natAbs*
          exactCap (approx (chartData o) n i.val (fourierMode k)):ℕ):ℝ) /
          ((massGrid*scale:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖∑ k : Width, (single (fourierMode k)
          (Complex.I*((fourierMode k:ℤ):ℂ)*(((approx (chartData o) n i.val (fourierMode k):GI):ℂ)/(scale:ℂ))) :
            Layer chartNu)‖ ≤ _
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [norm_single,geomFiberZ_weight,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
        have hK : |(fourierMode k:ℝ)|=((fourierMode k).natAbs:ℝ) := by
          rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
        rw [hK,mul_assoc]
        have h := productWeight_bound ((fourierMode_range k).trans (by decide))
          (approx (chartData o) n i.val (fourierMode k)) scale hs
        let z : ℂ := ((approx (chartData o) n i.val (fourierMode k):GI):ℂ)/(scale:ℂ)
        change ((fourierMode k).natAbs:ℝ)*(‖z‖*nu (fourierMode k))≤_
        rw [mul_comm ‖z‖]
        refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (fourierMode k).natAbs)).trans_eq ?_
        push_cast
        ring
      _ = _ := by
        rw [sum_comm,show capMass o 1 n=capMass o (1:Fin 2).val m.val from rfl,cap_index]
        simp only [fourierMode,Fin.val_one,pow_one,Rat.cast_div,Rat.cast_natCast,←sum_div,←Nat.cast_sum,m]
  · have h : approximateEuler o n=0 := by
      apply stage_ext
      intro i k
      rw [approximateEuler_rows,approximate_above_degree o (by omega)]
      simp [coeff,PiLp.zero_apply,toRealSeq_zero]
    rw [h,norm_zero]
    have hu : (masses o 1)[n]?=none := Array.getElem?_eq_none
      (by simpa only [masses,Array.size_ofFn] using not_lt.mp hn)
    rw [capMass,hu,Option.getD_none,Rat.cast_zero]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
