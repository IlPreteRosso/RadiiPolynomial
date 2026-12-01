import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.PhysicalCycles

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
noncomputable section

def distinguished (n : Fin 2) : Fin 3 := if n=0 then 0 else 2

private theorem nonzero_data (o : Label) (n : Fin 2) :
    (scale:ℤ) < 1000 * |(fieldAt (center o) n (distinguished n) 1).re| := by
  cases o <;> fin_cases n <;> native_decide

attribute [local irreducible] centerState center fieldAt
set_option maxRecDepth 8192 in
theorem harmonic_present (o : Label) (x : State) (n : Fin 2)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    coeffRow x n (distinguished n) 1 ≠ 0 := by
  intro hz
  let p:=Slot.mode n (distinguished n) 1
  have herr := lpOneAlg.norm_apply_le_norm (x-centerState o) p
  rw [lpOneAlg.norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,
    lpOneAlg.toRealSeq_sub,Pi.sub_apply] at herr
  have hz' : lpOneAlg.toRealSeq x p=0 := hz
  rw [hz',zero_sub,norm_neg] at herr
  have hrad : ‖x-centerState o‖ ≤ (correctionRadius o:ℝ) := by simpa only [mem_closedBall,dist_eq_norm] using hx
  have hw : 1≤w p := by norm_num [p,w,geom]
  have hb := (Complex.abs_re_le_norm (lpOneAlg.toRealSeq (centerState o) p)).trans
    ((le_mul_of_one_le_right (norm_nonneg _) hw).trans (herr.trans hrad))
  have he := center_field o n (distinguished n) 1
  change lpOneAlg.toRealSeq (centerState o) p = _ at he
  rw [he,Complex.div_natCast_re,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) scale)] at hb
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hn : (scale:ℝ)<1000*|(fieldAt (center o) n (distinguished n) 1).re| := by
    exact_mod_cast nonzero_data o n
  have hr : (correctionRadius o:ℝ)<1/1000 := by cases o <;> norm_num [correctionRadius]
  have hh := (div_lt_iff₀ hs).mp (hb.trans_lt hr)
  rw [← GaussianInt.intCast_re] at hh
  push_cast at hn
  linarith

private theorem constant_forces_zero {c : ℤ → ℂ} (hs : Summable fun k => ‖c k‖)
    {a : ℂ} (ha : ∀ t, Fourier.realization c t=a) : c 1=0 := by
  let d : ℤ → ℂ := fun k => if k=0 then a else 0
  have hd : Summable fun k => ‖d k‖ := summable_of_ne_finset_zero (s:={0}) (by
    intro k hk
    have hn : k≠0 := by simpa using hk
    simp [d,hn])
  have hsub : Summable fun k => ‖c k-d k‖ := (hs.add hd).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_sub_le _ _)
  have hzero : Fourier.realization (fun k => c k-d k)=0 := by
    funext t
    rw [show (fun k => c k-d k)=c-d from rfl,Fourier.realization_sub hs hd,ha]
    have hc : Fourier.realization d t=a := by
      unfold Fourier.realization
      rw [tsum_eq_single 0];simp [d]
      intro k hk;simp [d,hk]
    simp [hc]
  have e := congrFun (Fourier.eq_zero_of_realization_eq_zero hsub hzero) 1
  simpa [d] using e

theorem motion_nonconstant (o : Label) (x : State) (n : Fin 2)
    (hx : x ∈ closedBall (centerState o) (correctionRadius o:ℝ)) (he : mirrorX x=x) :
    ¬ ∃ a : ℝ, ∀ t, motion x n t (distinguished n)=a := by
  rintro ⟨a,ha⟩
  apply harmonic_present o x n hx
  apply constant_forces_zero (Fourier.summable_norm_of_summable_norm_derivCoeff (slope_summable n _ x))
    (a:=(a:ℂ))
  intro t
  have hw : 0<omega x := (cycle_signs o x hx).1
  have hh : omega x*(t/omega x)=t := by field_simp
  have h := value_of_motion x he n (distinguished n) (t/omega x)
  rw [ha,hh,value_series] at h
  exact h.symm

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
