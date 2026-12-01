import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.PhysicalChart

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.PhysicalCycles

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

/-! At normal coordinate zero the invariant chart is exactly the
original checked periodic motion with the same physical phase. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Function Set
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

omit [Fact (1 ≤ ↑ν)] in
theorem zero_section_scalar (a : FT ν) (ω ell θ t : ℝ) :
    complexTrajectory ν a ω ell 0 θ t =
      RadiiPolynomial.Fourier.realization (fun k => toRealSeq a (0,k)) (ω*(t+θ)) := by
  let g := fun p : ℕ×ℤ => toRealSeq a p * flowChar ω ell 0 θ t p
  let j := fun k : ℤ => ((0:ℕ),k)
  have hi : Function.Injective j := fun k l h=>congrArg Prod.snd h
  have hs : Function.support g⊆range j := by
    rintro ⟨n,k⟩ h
    by_cases hn : n=0
    · subst n
      exact ⟨k,rfl⟩
    · have h0 : g (n,k)=0 := by simp [g,flowChar,zero_pow hn]
      exact False.elim (h h0)
  unfold complexTrajectory
  change (∑' p,g p)=_
  rw [←hi.tsum_eq hs]
  apply tsum_congr
  intro k
  simp only [g,j,flowChar,Complex.ofReal_zero,pow_zero,one_mul,denominator,
    Nat.cast_zero,zero_mul,add_zero,Complex.ofReal_mul,Complex.ofReal_add]
  ring_nf

theorem zero_section_motion (a : Fin 3→FT chartNu) (x : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.State)
    (h0 : ∀ j k, toRealSeq (a j) (0,k)=coeffRow x 0 j k)
    (ell θ t : ℝ) :
    realTrajectory chartNu a (omega x) ell 0 θ t=motion x 0 (t+θ) := by
  funext i
  change (complexTrajectory chartNu (a i) (omega x) ell 0 θ t).re =
    (RadiiPolynomial.Fourier.realization (coeffRow x 0 i) (omega x*(t+θ))).re
  rw [zero_section_scalar chartNu,show (fun k => toRealSeq (a i) (0,k))=coeffRow x 0 i from funext (h0 i)]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
