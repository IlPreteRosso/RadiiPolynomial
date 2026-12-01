import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleCandidate

/-! The checked total defect implies invertibility of the archived
square head, so zero detection is available for each sampled order. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

theorem archive_far_nonneg (o : Label) (n : ℕ) : 0≤farBound (center o) n := by
  have h : 0≤centerMass (center o) := by cases o <;> native_decide
  have hTail : 0≤tailDivisorBound (center o) n := by
    change 0≤(scale:ℚ)/((denomLower (center o) n:ℕ):ℚ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_nonneg h hTail

theorem decoded_candidate_injective (o : Label) (s : ℕ×ℚ) (hs : s∈sampleCaps o) :
    Function.Injective (candidateReturn o s.1) := by
  let a := inverseMatrix o s.1
  let c := center o
  let v := allColumnMasses a
  let h := headBound (headMasses a c s.1)
  let f := farBound c s.1
  let g := midBound v c
  let d := derivBound v c
  have hf : 0≤f := archive_far_nonneg o s.1
  have hg : 0≤g := by
    dsimp [g,midBound]
    refine le_trans ?_ (le_max_right _ _)
    positivity
  have hd : 0≤d := by
    dsimp [d,derivBound]
    refine le_trans ?_ (le_max_right _ _)
    positivity
  have hρ : 0≤rho o := by cases o <;> norm_num [rho]
  have hgood := (all_sample_bounds o s hs).1
  have hle : h≤(assembledBound o s.1 a).1 := by
    change h≤h+max f (nearBound c v s.1)+rho o*(d+(s.1+2:ℕ)*g)
    have hfMax := hf.trans (le_max_left f (nearBound c v s.1))
    have hz : 0≤((s.1+2:ℕ):ℚ) := Nat.cast_nonneg _
    have hs : 0≤rho o*(d+(s.1+2:ℕ)*g) := mul_nonneg hρ (add_nonneg hd (mul_nonneg hz hg))
    linarith
  exact candidate_injective o s hs (hle.trans_lt hgood)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
