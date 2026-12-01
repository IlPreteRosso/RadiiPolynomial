import RadiiPolynomial.Examples.Marchal.Proof.Family.SymmetrySpace
import RadiiPolynomial.Examples.Marchal.Proof.Family.FamilyResidual

/-! The marked family and its physical parameter and time observations. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal

noncomputable section
local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
abbrev ClosedState := RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry.State


theorem phase_additive_modes (θ : ℝ) (k n : ℤ) :
    phase θ (k+n)=phase θ k*phase θ n := by
  unfold phase
  rw [←Complex.exp_add,Int.cast_add]
  congr 1
  ring

def partialEvalAlg (θ : ℝ) : Family →A[ℂ] FourierL1 sourceWeight :=
  evalSndAlg (prodWeight timeWeight parameterWeight) timeWeight (phase θ)
    (by simp [phase]) (phase_additive_modes θ)
    (fun k n => by simp [phase_norm, parameterWeight, unitWeight])


def scalarTimeEval (t : ℝ) : FourierL1 sourceWeight →A[ℂ] ℂ :=
  liftAlgHom (phase t) 1
    (fun k => by
      rw [phase_norm,one_mul,WeightedScalar.fiberTrivialization_weight]
      exact one_le_pow₀ Fact.out)
    (by simp [phase])
    (fun k l => phase_additive_modes t k l)

def scalarRealization (θ t : ℝ) : Family →A[ℂ] ℂ :=
  (scalarTimeEval t).comp (partialEvalAlg θ)


def trajectory (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (θ : ℝ) (j : Fin 10) (t : ℝ) : ℂ :=
  scalarRealization θ t (x j)


abbrev readReal (x : ClosedState) (θ : ℝ) (j : Fin 10) (t : ℝ) : ℝ :=
  (trajectory (fun i => x.val i) θ j t).re

abbrev readU (x : ClosedState) (θ : ℝ) (i : Fin 3) : ℝ→ℝ :=
  readReal x θ ⟨i.val+3,by omega⟩

abbrev readV (x : ClosedState) (θ : ℝ) (i : Fin 3) : ℝ→ℝ :=
  readReal x θ ⟨i.val+6,by omega⟩


abbrev Fibre := PiLp 1 (fun _ : Fin 10 => FourierL1 sourceWeight)

def fibrePoint (θ : ℝ) (x : Ambient) : Fibre := WithLp.toLp 1 (fun j => partialEval θ (x j))


def amplitude (x : ClosedState) (θ : ℝ) : ℝ := readReal x θ 0 0

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
