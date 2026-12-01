import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Numbers

/-! The radius, residual and derivative defect budgets for the regenerated degree-24
center, and the real closed coefficient space on which the radial theorem applies. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open Metric

def radius : ℝ := 0.0000411693
def displacementBound : ℝ := 0.0000112
def derivativeDefectBound : ℝ := 0.4
open RadiiPolynomial.lpOneAlg

private def coeffReal (n : Grid) : Family →L[ℝ] ℂ :=
  (coeffCLM n : Family →L[ℂ] ℂ).restrictScalars ℝ

private def reflectionConditions (n : Grid) :
    Family →L[ℝ] ℂ × ℂ × ℂ × ℝ :=
  (coeffReal (-n.1,n.2) - coeffReal n).prod
    ((coeffReal (n.1,-n.2.1,n.2.2) - coeffReal n).prod
      ((coeffReal (n.1,n.2.1,-n.2.2) - coeffReal n).prod
        (Complex.imCLM.comp (coeffReal n))))

def cosineSubspace : Submodule ℝ Family :=
  ⨅ n, (reflectionConditions n).toLinearMap.ker

private theorem mem_cosineSubspace_iff (u : Family) :
    u ∈ cosineSubspace ↔ CosineFamily u := by
  simp only [cosineSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · intro n
      simpa [reflectionConditions, coeffReal, coeffCLM_apply, sub_eq_zero] using congrArg Prod.fst (h n)
    · intro n
      simpa [reflectionConditions, coeffReal, coeffCLM_apply, sub_eq_zero] using congrArg (fun a => a.2.1) (h n)
    · intro n
      simpa [reflectionConditions, coeffReal, coeffCLM_apply, sub_eq_zero] using congrArg (fun a => a.2.2.1) (h n)
    · intro n
      simpa [reflectionConditions, coeffReal, coeffCLM_apply] using congrArg (fun a => a.2.2.2) (h n)
  · intro h n
    simp [reflectionConditions, coeffReal, coeffCLM_apply, h.spatial, h.param₁, h.param₂, h.real]

theorem isClosed_cosineSubspace : IsClosed (cosineSubspace : Set Family) := by
  have h : (cosineSubspace : Set Family) = ⋂ n, (reflectionConditions n).toLinearMap.ker := by
    ext u
    simp only [cosineSubspace, SetLike.mem_coe, Submodule.mem_iInf, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun n => (reflectionConditions n).isClosed_ker

abbrev CosineCoefficients := cosineSubspace

instance : CompleteSpace CosineCoefficients := isClosed_cosineSubspace.completeSpace_coe

noncomputable def cosineCenter : CosineCoefficients :=
  ⟨approximation, (mem_cosineSubspace_iff _).2 cosine_approximation⟩

theorem cosine_state (u : CosineCoefficients) : CosineFamily (u : Family) :=
  (mem_cosineSubspace_iff _).1 u.property

theorem cosine_mem {u : Family} (h : CosineFamily u) : u ∈ cosineSubspace :=
  (mem_cosineSubspace_iff u).mpr h

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
