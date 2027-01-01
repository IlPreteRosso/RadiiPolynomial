import RadiiPolynomial.Examples.IVP.Taylor.Example81.Algebra
import RadiiPolynomial.Certification.IVP.Taylor

/-!
# Reprice the Taylor data of Example 8.1 for weight 5/4

The original weight-one residual cap is too small here. The centre, finite
columns and radius are unchanged. Only the weight and the bounds change.
-/

namespace Example81.Cosine
open RadiiPolynomial IVP

/-- Reuse both matrices and the centre, including the cutoff. -/
def head : HeadData L N := { numerics with ν_q := 5 / 4 }

/-- The preconditioned residual, linear leakage and derivative variation at 5/4. -/
def budget : TaylorCertQ :=
  ⟨1758769836168841796875 / 62941271699524628426784768, Z₀_bound,
    33114314427925 / 413535288950784, 26975996441365 / 6696927756288, r_minus⟩

/-- The finite residual check on the original eleven coefficients. -/
theorem residual : head.ChecksY₀ f_cpoly x₀_q budget.Y₀ := by native_decide

end Example81.Cosine
