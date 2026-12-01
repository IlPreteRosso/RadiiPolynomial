import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadNorm
import RadiiPolynomial.Examples.Marchal.Proof.Center.TailNorm

/-! Residual bound in the actual Fourier–Chebyshev weighted product
state, before transfer from the finite dyadic model to the literal equation. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center

theorem rounded_Y :
    ‖roundedReturn rawAmbient‖ ≤ (7861188/10^15:ℝ) := by
  change ‖roundedHead rawAmbient+actualTail rawAmbient‖ ≤ _
  exact ((norm_add_le _ _).trans (add_le_add roundedHead_raw_norm roundedTail_raw_norm)).trans
    (by norm_num)

end RadiiPolynomial.Examples.Marchal.Internal.Center
