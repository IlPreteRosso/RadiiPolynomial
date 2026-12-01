import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEvaluation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.LocalFlow

/-! The real Lorenz trajectories supplied by the full coefficient
invariance equations for the Fourier–Taylor chart. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart

open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped ComplexConjugate Topology
open Complex Function Filter Set

variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def conjugateSymmetric (a : FT ν) : Prop :=
  ∀ (n : ℕ) (k : ℤ), toRealSeq a (n,-k)=conj (toRealSeq a (n,k))

private theorem flowChar_conj (ω ell σ θ t : ℝ) (n : ℕ) (k : ℤ) :
    flowChar ω ell σ θ t (n,-k)=conj (flowChar ω ell σ θ t (n,k)) := by
  simp only [flowChar,denominator,map_mul,map_add,map_pow,Complex.conj_ofReal,
    Complex.conj_I,map_natCast,map_intCast,Int.cast_neg,←Complex.exp_conj]
  congr 2
  ring

omit [Fact (1 ≤ ↑ν)] in
theorem trajectory_reality {a : FT ν} (ha : conjugateSymmetric ν a)
    (ω ell σ θ t : ℝ) :
    ((complexTrajectory ν a ω ell σ θ t).re:ℂ)=complexTrajectory ν a ω ell σ θ t := by
  apply Complex.conj_eq_iff_re.1
  rw [complexTrajectory,Complex.conj_tsum]
  let e : (ℕ×ℤ) ≃ (ℕ×ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg ℤ)
  refine (tsum_congr fun ⟨n,k⟩ => ?_).trans (e.tsum_eq _)
  change conj (toRealSeq a (n,k)*flowChar ω ell σ θ t (n,k)) =
    toRealSeq a (n,-k)*flowChar ω ell σ θ t (n,-k)
  rw [map_mul,ha,flowChar_conj]

def realTrajectory (a : Fin 3→FT ν) (ω ell σ θ t : ℝ) : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.Spatial :=
  fun i => (complexTrajectory ν (a i) ω ell σ θ t).re

def fieldFT (a : Fin 3→FT ν) : Fin 3→FT ν :=
  ![10*(a 1-a 0),a 0*(28-a 2)-a 1,a 0*a 1-(8/3:ℂ) • a 2]

/-- Coefficient form of the chart invariance equation, in physical
phase and using the already selected real Floquet exponent. -/
def ChartEquation (a : Fin 3→FT ν) (ω ell : ℝ) : Prop :=
  ∀ (i : Fin 3) (p : ℕ×ℤ),
    denominator ω ell p.1 p.2*toRealSeq (a i) p=toRealSeq (fieldFT ν a i) p

private theorem field_realization (a : Fin 3→FT ν) (ω ell σ θ t : ℝ)
    (symm : ∀ j, conjugateSymmetric ν (a j)) (hσ : |σ|≤1) (ht : ell*t≤0) (i : Fin 3) :
    (complexTrajectory ν (fieldFT ν a i) ω ell σ θ t).re =
      RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (realTrajectory ν a ω ell σ θ t) i := by
  let e := trajectoryEval ν ω ell σ θ t hσ ht
  let z := realTrajectory ν a ω ell σ θ t
  have he (j : Fin 3) : e (a j) = (z j:ℂ) :=
    (eval_trajectory ν _ _ _ _ _ _ hσ ht).trans (trajectory_reality ν (symm j) _ _ _ _ _).symm
  change (e (fieldFT ν a i)).re = RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz z i
  fin_cases i
  · change (e (fieldFT ν a 0)).re = 10*(z 1-z 0)
    simp [fieldFT,he,map_ofNat,←Complex.ofReal_sub]
  · change (e (fieldFT ν a 1)).re = z 0*(28-z 2)-z 1
    simp [fieldFT,he,map_ofNat]
  · change (e (fieldFT ν a 2)).re = z 0*z 1-(8/3)*z 2
    simp [fieldFT,he,smul_eq_mul,←Complex.ofReal_mul]

theorem realTrajectory_continuousOn (a : Fin 3→FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1) :
    ContinuousOn (realTrajectory ν a ω ell σ θ) {t:ℝ | ell*t≤0} := by
  apply continuousOn_pi.mpr
  intro i
  exact Complex.continuous_re.comp_continuousOn (continuousOn_trajectory ν (a i) ω ell σ θ hσ)

theorem physical_invariance (a : Fin 3→FT ν) (ω ell σ θ : ℝ)
    (h : ChartEquation ν a ω ell) (symm : ∀ i, conjugateSymmetric ν (a i))
    (hσ : |σ|≤1) (s : Set ℝ) (hs : IsOpen s) (hs' : IsPreconnected s)
    (hSide : ∀ t∈s, ell*t≤0) {t : ℝ} (ht : t∈s) :
    HasDerivAt (realTrajectory ν a ω ell σ θ)
      (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (realTrajectory ν a ω ell σ θ t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hm : Summable fun p : ℕ×ℤ => ‖denominator ω ell p.1 p.2*toRealSeq (a i) p‖ :=
    (ft_abs_summable ν (fieldFT ν a i)).congr (fun p => by rw [h i p])
  have T := derivative_trajectory ν (a i) ω ell σ θ hσ hm s hs hs' hSide ht
  have he : (∑' p : ℕ×ℤ, denominator ω ell p.1 p.2*toRealSeq (a i) p*flowChar ω ell σ θ t p) =
      complexTrajectory ν (fieldFT ν a i) ω ell σ θ t := by
    unfold complexTrajectory
    apply tsum_congr
    intro p
    rw [h i p]
  have hT := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t T
  change HasDerivAt (fun s => realTrajectory ν a ω ell σ θ s i)
    ((∑' p : ℕ×ℤ, denominator ω ell p.1 p.2 * toRealSeq (a i) p*flowChar ω ell σ θ t p).re) t
    at hT
  rw [he,field_realization ν a _ _ _ _ _ symm hσ (hSide t ht)] at hT
  exact hT

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
