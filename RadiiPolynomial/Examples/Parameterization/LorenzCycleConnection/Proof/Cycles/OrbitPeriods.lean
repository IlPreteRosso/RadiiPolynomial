import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CyclesAndFrames

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier Metric
open scoped ComplexConjugate
noncomputable section

private theorem phase_shift (a : ℤ → ℂ) (s t : ℝ) :
    Fourier.realization (fun k => a k*character k s) t = Fourier.realization a (t+s) := by
  unfold Fourier.realization
  apply tsum_congr;intro k
  unfold character
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add];ring

private theorem angular_period {a : ℤ → ℂ} (ha : Summable fun k => ‖a k‖) (h1 : a 1≠0)
    {s : ℝ} (h : Function.Periodic (Fourier.realization a) s) :
    ∃ i : ℤ, s=(i:ℝ)*(2*Real.pi) := by
  let b := fun k => a k*character k s
  have hb : Summable fun k => ‖b k‖ := by simpa [b,character_norm] using ha
  have hd : Summable fun k => ‖b k - a k‖ :=
    (hb.add ha).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have he : Fourier.realization (fun k => b k-a k)=0 := by
    funext t
    rw [show (fun k => b k-a k)=b-a from rfl,Fourier.realization_sub hb ha]
    simp only [b,phase_shift,h t,sub_self,Pi.zero_apply]
  have hc := congrFun (Fourier.eq_zero_of_realization_eq_zero hd he) 1
  change a 1*character 1 s - a 1 = 0 at hc
  have hz : a 1*(character 1 s-1)=0 := by linear_combination hc
  have hi := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h1)
  rw [character,Int.cast_one,one_mul,Complex.exp_eq_one_iff] at hi
  obtain ⟨i,heq⟩:=hi
  refine ⟨i,?_⟩
  simpa [Complex.mul_im,Complex.mul_re] using congrArg Complex.im heq

theorem positive_period_minimal (o : Label) (x : State)
    (hx : x ∈ closedBall (centerState o) (correctionRadius o:ℝ)) (he : mirrorX x=x) {T : ℝ}
    (hT : 0<T) (hP : Function.Periodic (motion x 0) T) :
    2*Real.pi/omega x ≤ T := by
  have hw : 0<omega x := (cycle_signs o x hx).1
  let j:=distinguished 0
  let a:=coeffRow x 0 j
  have ha := Fourier.summable_norm_of_summable_norm_derivCoeff (slope_summable 0 j x)
  have hp : Function.Periodic (Fourier.realization a) (omega x*T) := by
    intro t
    have ht : omega x*(t/omega x)=t := by field_simp
    have hst : omega x*(t/omega x+T)=t+omega x*T := by rw [mul_add,ht]
    have h := congrFun (hP (t/omega x)) j
    have hl := value_of_motion x he 0 j (t/omega x+T)
    have hr := value_of_motion x he 0 j (t/omega x)
    rw [h,hst,value_series] at hl
    rw [ht,value_series] at hr
    exact hl.symm.trans hr
  obtain ⟨k,hk⟩ := angular_period ha (harmonic_present o x 0 hx) hp
  have hpi : (0:ℝ)<2*Real.pi := by positivity
  have hpos : 0<(k:ℝ) := pos_of_mul_pos_left (hk ▸ mul_pos hw hT) hpi.le
  have hle : (1:ℝ) ≤ k := by exact_mod_cast (Int.add_one_le_of_lt (show 0<k by exact_mod_cast hpos))
  rw [div_le_iff₀ hw,mul_comm T,hk]
  simpa using mul_le_mul_of_nonneg_right hle hpi.le

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
