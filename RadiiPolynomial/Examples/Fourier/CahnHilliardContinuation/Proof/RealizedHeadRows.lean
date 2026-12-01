import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.HeadBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ArrayRealization
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.WitnessMass

/-! The exact finite inverse action on all 21 parameter rows, after
realizing each Laurent polynomial in the Banach coefficient algebra. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

def inverseParamRow (i j : ℕ) : Family :=
  realizedShift (0,24,24) (headInput3 i j)

def rawParamRow (j : ℕ) : Family :=
  realizedShift (0,74,74) (headRaw3 j)

theorem realized_head_row (i : Fin 21) :
    (∑ j ∈ Finset.range 21, inverseParamRow i j * rawParamRow j) =
      realizedShift (0,98,98) (headTable3 i) := by
  have h := congrArg (realizedShift (0,98,98)) (head_box_identity i)
  simp only [headEquation3, realizedShift, map_sum, Finset.mul_sum] at h
  change _ = familyAtom (-(0,98,98)) * familyRealize (headTable3 i)
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  change inverseParamRow i j * rawParamRow j =
    realizedShift (0,98,98) (headInput3 i j * headRaw3 j)
  have ho : ((0,98,98):Grid) = ((0,24,24):Grid)+((0,74,74):Grid) := rfl
  rw [ho, realizedShift_mul]
  rfl

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
