import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.EndpointData
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal

/-! The scalar Fourier part of the paper's continuation tail at K = 70.
The matrix head, tensor-space realization and coupled derivative are separate. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail

open RadiiPolynomial RadiiPolynomial.Examples.Marchal
open RadiiPolynomial.Fourier RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section

def tailSymbol (k : ℤ) : ℂ :=
  if 70 < k.natAbs then (I * (k : ℂ))⁻¹ else 0

theorem tailSymbol_bound (k : ℤ) : ‖tailSymbol k‖ ≤ 1 / 71 := by
  unfold tailSymbol
  split_ifs with hk
  · rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        ← Int.cast_abs, ← Nat.cast_natAbs]
    have h : (71 : ℝ) ≤ k.natAbs := by exact_mod_cast (Nat.succ_le_of_lt hk)
    rw [one_div, inv_le_inv₀ (by linarith) (by norm_num)]
    exact h
  · norm_num

def tailInverse (ν : PosReal) : FourierL1 ν →L[ℂ] FourierL1 ν :=
  diagCLM tailSymbol (1 / 71) tailSymbol_bound

end

end RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
