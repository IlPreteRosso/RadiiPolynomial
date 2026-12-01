import RadiiPolynomial.Examples.Marchal.CenterInput
import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterData

/-! The reader's center in `CenterInput.lean` equals the center used by the proof. -/
namespace RadiiPolynomial.Examples.Marchal.CenterInput

open RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual

theorem pair_eq_proof (j : ℕ) (k n : ℤ) : pair j k n = center j k n := rfl

theorem ambient_eq_proof : ambient = regeneratedAmbient := by
  have h : lane = regenerated := by
    funext i
    apply ext_toRealSeq
    funext p
    rw [lane_coeff, regenerated_coeff]
    have hp : p ∈ grid ↔ indexed 70 20 p := by simp [grid, indexed]
    have hAtom : atomValue i p = nominal i p := by
      simp only [atomValue, nominal, pair_eq_proof, scaleNat, gauss]
    exact if_congr hp hAtom rfl
  exact congrArg (WithLp.toLp 1) h

end RadiiPolynomial.Examples.Marchal.CenterInput
