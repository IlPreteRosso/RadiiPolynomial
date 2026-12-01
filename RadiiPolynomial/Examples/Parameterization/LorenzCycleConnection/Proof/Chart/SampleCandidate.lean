import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleNorm

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleTailSymbol

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleDefectBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleMatrices

/-! The finite inverse and diagonal coming from the archived data
are assembled as a bounded weak-to-strong operator. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def candidateReturn (o : Label) (n : ℕ) : WeakStage chartNu→L[ℂ] Stage chartNu :=
  (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (weakPreconditioner chartNu (rawInverseMatrix (inverseMatrix o n)) (tailReturnSymbol o n)
      ((scale:ℝ)/(frequency (center o):ℝ)) (tail_return_weak_column o n))

private def MatrixDigits (a : Array (Array GI)) : Prop :=
  ∀ i j : Key, |(entryAt a i.val j.val).re|≤2^40 ∧ |(entryAt a i.val j.val).im|≤2^40

private instance (a : Array (Array GI)) : Decidable (MatrixDigits a) := by
  unfold MatrixDigits
  infer_instance

private theorem matrix_digit_limits (o : Label) (p : ℕ×ℚ) (hp : p∈RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget.sampleCaps o) :
    MatrixDigits (inverseMatrix o p.1) := by
  have H : ∀ o : Label, ∀ p : Fin (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget.sampleCaps o).length,
      MatrixDigits (inverseMatrix o ((RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget.sampleCaps o)[p.val]).1) := by
    intro o
    cases o <;> native_decide
  obtain ⟨g,hl,hg⟩ := List.mem_iff_getElem.mp hp
  exact hg ▸ H o ⟨g,hl⟩

private theorem kernel_digit_limits : ∀ (o : Label) (i j : Fin 3) (p : Width),
    |(opNumerator (center o) i.val j.val (100-(p.val:ℤ))).re|≤2^90 ∧
    |(opNumerator (center o) i.val j.val (100-(p.val:ℤ))).im|≤2^90 := by
  intro o
  cases o <;> native_decide

theorem sample_digits_safe (o : Label) (p : ℕ×ℚ) (hp : p∈RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget.sampleCaps o) :
    ∀ i : Key, ∀ j : Fin 3,
      safe (GProduct (inverseMatrix o p.1) (center o) i.val j.val) :=
  GProduct_safe _ _ (matrix_digit_limits o p hp) (kernel_digit_limits o)

theorem candidate_injective (o : Label) (p : ℕ×ℚ) (hp : p∈RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget.sampleCaps o)
    (hHead : headBound (headMasses (inverseMatrix o p.1) (center o) p.1)<1) :
    Function.Injective (candidateReturn o p.1) := by
  apply Function.Injective.comp (flatEquiv chartNu).symm.injective
  apply weakPreconditioner_injective
  · exact sampled_head_injective o p.1 _ (sample_digits_safe o p hp) hHead
  · intro q hq
    exact tail_return_nonzero o p.1 q hq

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
