import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

import Mathlib.Algebra.Order.Ring.Pow

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ScalarSecant

/-! Quantitative phase and phase-derivative comparison for Fourier
traces. The reference trace can have a different physical frequency. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial.Fourier Set Complex

def trace (c : ℤ→ℂ) (ω t : ℝ) : ℝ := realRealization c (ω*t)
def traceDeriv (c : ℤ→ℂ) (ω t : ℝ) : ℝ :=
  ω*realRealization (derivCoeff c) (ω*t)

theorem trace_hasDerivAt {c : ℤ→ℂ} (hc : Summable (fun k => ‖derivCoeff c k‖))
    (ω t : ℝ) : HasDerivAt (trace c ω) (traceDeriv c ω t) t := by
  have hs : HasDerivAt (fun s : ℝ => ω*s) ω t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul ω
  exact (hasDerivAt_realRealization hc (ω*t)).scomp t hs

private theorem eval_abs_le {c : ℤ→ℂ} (h : Summable (fun n => ‖c n‖)) (t : ℝ) :
    |realRealization c t| ≤ ∑' k, ‖c k‖ := by
  refine (Complex.abs_re_le_norm (realization c t)).trans ?_
  have hm (k : ℤ) : ‖c k * Complex.exp (k*t*I)‖=‖c k‖ := by
    rw [norm_mul,norm_exp_mul_I,mul_one]
  rw [realization]
  exact (norm_tsum_le_tsum_norm (h.congr fun k => (hm k).symm)).trans_eq (tsum_congr hm)

private theorem eval_sub {c d : ℤ→ℂ} (hc : Summable fun k => ‖c k‖)
    (hd : Summable fun k => ‖d k‖) (t : ℝ) :
    realRealization (c-d) t=realRealization c t-realRealization d t := by
  rw [realRealization,realization_sub hc hd,Complex.sub_re]
  rfl

private theorem eval_const_change {c : ℤ→ℂ} (hc : Summable fun k => ‖derivCoeff c k‖)
    {d : ℝ} (hD : (∑' k, ‖derivCoeff c k‖) ≤ d) (t s : ℝ) :
    |realRealization c t-realRealization c s| ≤ d*|t-s| := by
  let f := realRealization c
  let g := realRealization (derivCoeff c)
  obtain ⟨a,ha,h⟩ := RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.scalar_secant f g
    (fun x _ => (hasDerivAt_realRealization hc x).hasDerivWithinAt)
    (show t∈Icc (min t s) (max t s) from ⟨min_le_left ..,le_max_left ..⟩)
    (show s∈Icc (min t s) (max t s) from ⟨min_le_right ..,le_max_right ..⟩)
  change |f t-f s| ≤ _
  rw [h,abs_mul]
  exact mul_le_mul_of_nonneg_right ((eval_abs_le hc a).trans hD) (abs_nonneg _)

theorem geom_weight_at_least_one {ν : ℝ} (hν : 1≤ν) (k : ℤ) :
    1 ≤ ν^k.natAbs := one_le_pow₀ hν

theorem geom_weight_majorizes_mode {ν : ℝ} (hν : 1<ν) (k : ℤ) :
    (k.natAbs:ℝ) ≤ ν^k.natAbs/(ν-1) := by
  have hb := one_add_mul_le_pow (a:=ν-1) (by linarith) k.natAbs
  have hq : 1+(ν-1:ℝ)=ν := by ring
  rw [hq] at hb
  apply (le_div_iff₀ (sub_pos.mpr hν)).mpr
  linarith

private theorem deriv_sub (c d : ℤ→ℂ) :
    derivCoeff (c-d)=derivCoeff c-derivCoeff d := by
  funext k
  simp only [derivCoeff,Pi.sub_apply,mul_sub]

theorem trace_value_budget (ν : ℝ) (hν : 1<ν) {c d : ℤ→ℂ}
    (hc : Summable fun k => ‖c k‖) (hd : Summable fun k => ‖d k‖)
    (hw : Summable fun k => ‖c k-d k‖ * ν^k.natAbs)
    {E D1 : ℝ} (hE : (∑' k, ‖c k-d k‖ * ν^k.natAbs)≤E)
    (hd1 : Summable fun k => ‖derivCoeff d k‖)
    (hD1 : (∑' k, ‖derivCoeff d k‖)≤D1)
    (ω ω₀ t : ℝ) (ht : |t|≤1) :
    |trace c ω t-trace d ω₀ t| ≤ E+|ω-ω₀| *D1 := by
  have hs : Summable (fun k => ‖(c-d) k‖) :=
    hw.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k => by
      rw [Pi.sub_apply]
      exact le_mul_of_one_le_right (norm_nonneg _) (geom_weight_at_least_one hν.le k))
  have heval : |realRealization c (ω*t)-realRealization d (ω*t)| ≤ E := by
    rw [←eval_sub hc hd]
    refine (eval_abs_le hs (ω*t)).trans ((hs.tsum_le_tsum ?_ hw).trans hE)
    intro k
    rw [Pi.sub_apply]
    exact le_mul_of_one_le_right (norm_nonneg _) (geom_weight_at_least_one hν.le k)
  have hd0 := eval_const_change hd1 hD1 (ω*t) (ω₀*t)
  have hD : 0≤D1 := (tsum_nonneg fun _ => norm_nonneg _).trans hD1
  have hphase : |ω*t-ω₀*t| ≤ |ω-ω₀| := by
    rw [←sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have hdE : |realRealization d (ω*t)-realRealization d (ω₀*t)| ≤ |ω-ω₀| *D1 :=
    hd0.trans ((mul_le_mul_of_nonneg_left hphase hD).trans_eq (mul_comm _ _))
  rw [trace,trace,show realRealization c (ω*t)-realRealization d (ω₀*t) =
    (realRealization c (ω*t)-realRealization d (ω*t))+
    (realRealization d (ω*t)-realRealization d (ω₀*t)) by ring]
  exact (abs_add_le _ _).trans (add_le_add heval hdE)

theorem trace_derivative_budget (ν : ℝ) (hν : 1<ν) {c d : ℤ→ℂ}
    (hc1 : Summable fun k => ‖derivCoeff c k‖)
    (hd1 : Summable fun k => ‖derivCoeff d k‖)
    (hd2 : Summable fun k => ‖derivCoeff (derivCoeff d) k‖)
    (hw : Summable fun k => ‖c k-d k‖ * ν^k.natAbs)
    {E D1 D2 : ℝ} (hE : (∑' k, ‖c k-d k‖ * ν^k.natAbs)≤E)
    (hD1 : (∑' k, ‖derivCoeff d k‖)≤D1)
    (hD2 : (∑' k, ‖derivCoeff (derivCoeff d) k‖)≤D2)
    (ω ω₀ t : ℝ) (ht : |t|≤1) :
    |traceDeriv c ω t-traceDeriv d ω₀ t| ≤
      |ω| *(E/(ν-1))+|ω-ω₀| *(D1+|ω₀| *D2) := by
  let u := derivCoeff c
  let v := derivCoeff d
  have hδ : Summable (fun k => ‖(u-v) k‖) := by
    have h := hc1.add hd1
    exact h.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k => norm_sub_le _ _)
  have hδ' (k : ℤ) : ‖(u-v) k‖ ≤ (‖c k-d k‖*ν^k.natAbs)/(ν-1) := by
    rw [show u-v=derivCoeff (c-d) from (deriv_sub c d).symm,norm_derivCoeff,Pi.sub_apply]
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (geom_weight_majorizes_mode hν k) (norm_nonneg _)
  have hm : (∑' k, ‖(u-v) k‖) ≤ E/(ν-1) := by
    refine (hδ.tsum_le_tsum hδ' (hw.div_const _)).trans ?_
    simpa only [tsum_div_const] using div_le_div_of_nonneg_right hE (sub_nonneg.mpr hν.le)
  have ha : |realRealization u (ω*t)-realRealization v (ω*t)| ≤ E/(ν-1) := by
    rw [←eval_sub hc1 hd1]
    exact (eval_abs_le hδ _).trans hm
  have hb : |realRealization v (ω*t)|≤D1 := (eval_abs_le hd1 _).trans hD1
  have hc : |realRealization v (ω*t)-realRealization v (ω₀*t)|≤|ω-ω₀| *D2 := by
    have hf : |ω*t-ω₀*t|≤|ω-ω₀| := by
      rw [←sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ht
    have hD : 0≤D2 := (tsum_nonneg fun _=>norm_nonneg _).trans hD2
    exact (eval_const_change hd2 hD2 _ _).trans
      ((mul_le_mul_of_nonneg_left hf hD).trans_eq (mul_comm _ _))
  change |ω*realRealization u (ω*t)-ω₀*realRealization v (ω₀*t)|≤_
  rw [show ω*realRealization u (ω*t)-ω₀*realRealization v (ω₀*t) =
    (ω*(realRealization u (ω*t)-realRealization v (ω*t))+(ω-ω₀)*realRealization v (ω*t))+
      ω₀*(realRealization v (ω*t)-realRealization v (ω₀*t)) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have ha' := mul_le_mul_of_nonneg_left ha (abs_nonneg ω)
  have hb' := mul_le_mul_of_nonneg_left hb (abs_nonneg (ω-ω₀))
  have hc' := mul_le_mul_of_nonneg_left hc (abs_nonneg ω₀)
  nlinarith only [ha',hb',hc']

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
