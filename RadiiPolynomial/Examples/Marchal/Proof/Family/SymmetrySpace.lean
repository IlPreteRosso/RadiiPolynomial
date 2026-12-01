import RadiiPolynomial.Examples.Marchal.Proof.Family.FamilyResidual
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The closed coefficient state with the sum norm of (44). -/
namespace RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry

open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open scoped ENNReal

noncomputable section

abbrev Ambient := PiLp 1 (fun _ : Fin 10 => Family)

def rowCoeff (i : Fin 10) (p : ℤ × ℤ) : Ambient →L[ℂ] ℂ :=
  (coeffCLM p).comp (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) i)

def allowedMode (i : Fin 10) (k : ℤ) : Prop :=
  if i.val < 3 then k = 0
  else if i = 5 ∨ i = 8 then k % 2 = 1
  else k % 2 = 0

def reflectionSign (i : Fin 10) : ℂ :=
  if i = 4 ∨ i = 6 ∨ i = 8 then -1 else 1

def parameterReflectionDefect (i : Fin 10) (p : ℤ × ℤ) : Ambient →L[ℂ] ℂ :=
  rowCoeff i (p.1, -p.2) - rowCoeff i p

/-- w is bilateral in the even time frequencies and has no time-reflection law. -/
def timeReflectionDefect (i : Fin 10) (p : ℤ × ℤ) : Ambient →L[ℂ] ℂ :=
  if i = 9 then 0 else rowCoeff i (-p.1, p.2) - reflectionSign i • rowCoeff i p

def supportDefect (i : Fin 10) (p : ℤ × ℤ) : Ambient →L[ℂ] ℂ := by
  classical
  exact if allowedMode i p.1 then 0 else rowCoeff i p

def stateSubmodule : Submodule ℂ Ambient :=
  (⨅ i, ⨅ p, (parameterReflectionDefect i p).ker) ⊓
  (⨅ i, ⨅ p, (timeReflectionDefect i p).ker) ⊓
  (⨅ i, ⨅ p, (supportDefect i p).ker)

theorem stateSubmodule_closed : IsClosed (stateSubmodule : Set Ambient) := by
  simp only [stateSubmodule, Submodule.coe_inf, Submodule.coe_iInf]
  exact ((isClosed_iInter fun i => isClosed_iInter fun p =>
    (parameterReflectionDefect i p).isClosed_ker).inter
    (isClosed_iInter fun i => isClosed_iInter fun p =>
      (timeReflectionDefect i p).isClosed_ker)).inter
    (isClosed_iInter fun i => isClosed_iInter fun p => (supportDefect i p).isClosed_ker)

abbrev State := ↥stateSubmodule

instance : CompleteSpace State := stateSubmodule_closed.isComplete.completeSpace_coe

end
end RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
