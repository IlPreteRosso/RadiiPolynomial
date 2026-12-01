import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalTail

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

import Mathlib.Analysis.Calculus.FDeriv.Extend

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Fourier–Taylor evaluation along the linearized phase/normal flow. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart

open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex Set Filter Function
open scoped Topology

abbrev tWeight : ℕ → ℝ := unitWeight
abbrev fWeight (ν : PosReal) (k : ℤ) : ℝ := (ν:ℝ)^k.natAbs

variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

abbrev FT := l1Product ℂ tWeight (fWeight ν)

theorem ftWeight_ge_one (p : ℕ×ℤ) :
    1 ≤ FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight tWeight (fWeight ν))) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  change 1 ≤ (1:ℝ)*(ν:ℝ)^p.2.natAbs
  rw [one_mul]
  exact one_le_pow₀ (Fact.out : 1≤(ν:ℝ))

theorem ft_abs_summable (x : FT ν) : Summable (fun p => ‖toRealSeq x p‖) := by
  refine (summable_norm x).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [norm_eq_abs_toReal_mul_weight]
  exact le_mul_of_one_le_right (norm_nonneg _) (ftWeight_ge_one ν p)

/-- Step multiplier for one Fourier–Taylor monomial. The orbit's
physical phase flows at unit speed and the normal variable at rate ell. -/
def flowChar (ω ell σ θ t : ℝ) (p : ℕ×ℤ) : ℂ :=
  ((σ:ℂ)^p.1) * Complex.exp (denominator ω ell p.1 p.2*(t:ℂ)
    + Complex.I*(ω:ℂ)*(p.2:ℂ)*(θ:ℂ))

theorem flowChar_zero (ω ell σ θ t : ℝ) : flowChar ω ell σ θ t (0 : ℕ×ℤ)=1 := by
  simp [flowChar,denominator]

theorem flowChar_add (ω ell σ θ t : ℝ) (p q : ℕ×ℤ) :
    flowChar ω ell σ θ t (p+q)=flowChar ω ell σ θ t p*flowChar ω ell σ θ t q := by
  simp only [flowChar,denominator,Prod.fst_add,Prod.snd_add,Nat.cast_add,Int.cast_add,pow_add]
  have he : ((Complex.I*(ω:ℂ)*((p.2:ℂ)+(q.2:ℂ))+
        ((p.1:ℂ)+(q.1:ℂ))*(ell:ℂ))*(t:ℂ)+
        Complex.I*(ω:ℂ)*((p.2:ℂ)+(q.2:ℂ))*(θ:ℂ)) =
      (Complex.I*(ω:ℂ)*(p.2:ℂ)+(p.1:ℂ)*(ell:ℂ))*(t:ℂ)+
        Complex.I*(ω:ℂ)*(p.2:ℂ)*(θ:ℂ) +
      ((Complex.I*(ω:ℂ)*(q.2:ℂ)+(q.1:ℂ)*(ell:ℂ))*(t:ℂ)+
        Complex.I*(ω:ℂ)*(q.2:ℂ)*(θ:ℂ)) := by ring
  rw [he,Complex.exp_add]
  ring

private theorem exp_real_part (ω ell θ t : ℝ) (p : ℕ×ℤ) :
    (denominator ω ell p.1 p.2*(t:ℂ)+Complex.I*(ω:ℂ)*(p.2:ℂ)*(θ:ℂ)).re =
      (p.1:ℝ)*ell*t := by
  simp [denominator,Complex.mul_re,Complex.mul_im]

theorem norm_flowChar (ω ell σ θ t : ℝ) (p : ℕ×ℤ) :
    ‖flowChar ω ell σ θ t p‖=|σ|^p.1*Real.exp ((p.1:ℝ)*ell*t) := by
  rw [flowChar,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,exp_real_part]

theorem norm_flowChar_le_one {ω ell σ θ t : ℝ} (hσ : |σ|≤1) (ht : ell*t≤0) (p : ℕ×ℤ) :
    ‖flowChar ω ell σ θ t p‖≤1 := by
  rw [norm_flowChar]
  have h1 := pow_le_one₀ (abs_nonneg σ) hσ (n:=p.1)
  have h2 : Real.exp ((p.1:ℝ)*ell*t)≤1 := by
    rw [mul_assoc,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht
  simpa using mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one

def trajectoryEval (ω ell σ θ t : ℝ) (hσ : |σ|≤1) (ht : ell*t≤0) :
    FT ν →A[ℂ] ℂ :=
  liftAlgHom (flowChar ω ell σ θ t) 1
    (fun p => (norm_flowChar_le_one hσ ht p).trans (by simpa only [one_mul] using ftWeight_ge_one ν p))
    (flowChar_zero ω ell σ θ t) (flowChar_add ω ell σ θ t)

def complexTrajectory (a : FT ν) (ω ell σ θ t : ℝ) : ℂ :=
  ∑' p : ℕ×ℤ, toRealSeq a p * flowChar ω ell σ θ t p

theorem eval_trajectory (a : FT ν) (ω ell σ θ t : ℝ) (hσ : |σ|≤1) (ht : ell*t≤0) :
    trajectoryEval ν ω ell σ θ t hσ ht a=complexTrajectory ν a ω ell σ θ t := rfl

theorem continuousOn_trajectory (a : FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1) :
    ContinuousOn (complexTrajectory ν a ω ell σ θ) {t : ℝ | ell*t≤0} := by
  apply continuousOn_tsum (u:=fun p => ‖toRealSeq a p‖) ?_ (ft_abs_summable ν a)
  · intro p t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_flowChar_le_one hσ ht p)
  · intro p
    unfold flowChar
    fun_prop

private theorem flowChar_deriv (ω ell σ θ t : ℝ) (p : ℕ×ℤ) :
    HasDerivAt (flowChar ω ell σ θ · p)
      (denominator ω ell p.1 p.2*flowChar ω ell σ θ t p) t := by
  let d := denominator ω ell p.1 p.2
  let b := Complex.I*(ω:ℂ)*(p.2:ℂ)*(θ:ℂ)
  have he := (((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul d).add_const b).cexp
  have hf := he.const_mul ((σ:ℂ)^p.1)
  convert hf using 1
  · rfl
  · simp only [flowChar,ofRealCLM_apply,ofReal_one,mul_one,d,b]
    ring

theorem derivative_trajectory (a : FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1)
    (hm : Summable fun p : ℕ×ℤ => ‖denominator ω ell p.1 p.2*toRealSeq a p‖)
    (s : Set ℝ) (hs : IsOpen s) (hs' : IsPreconnected s)
    (hSide : ∀ t∈s, ell*t≤0) {t : ℝ} (ht : t∈s) :
    HasDerivAt (complexTrajectory ν a ω ell σ θ)
      (∑' p : ℕ×ℤ, (denominator ω ell p.1 p.2*toRealSeq a p)*flowChar ω ell σ θ t p) t := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun p z => toRealSeq a p*flowChar ω ell σ θ z p)
    (g':=fun p z => denominator ω ell p.1 p.2*toRealSeq a p*flowChar ω ell σ θ z p)
    hm hs hs' (y₀:=t) ?_ ?_ ht ?_ ht
  · intro p z hz
    have h := (flowChar_deriv ω ell σ θ z p).const_mul (toRealSeq a p)
    convert h using 1
    ring
  · intro p z hz
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_flowChar_le_one hσ (hSide z hz) p)
  · apply Summable.of_norm
    refine (ft_abs_summable ν a).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_flowChar_le_one hσ (hSide t ht) p)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
