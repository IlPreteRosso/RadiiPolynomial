import RadiiPolynomial.Algebra.Polynomial.CompPoly.FiniteConvolution
import RadiiPolynomial.Certification.Fourier.Head

/-!
# The evaluation bridge of a rational Fourier record

A rational record stores finitely supported coefficient data over the Gaussian rationals,
`x i : FinCoeff M GaussianRat`, and computes the polynomial rows and their partial derivatives at
`x` exactly by `CompPoly.evalFin`. The semantic side is the raw convolution polynomial
`PolynomialFace.rawEval` at the complex coefficient families `c i n = toC (pairCoeff (x i) n)`.
The bridge `rawEval_eq_toC_pairCoeff_evalFin` identifies the two for every syntax `P` (so for
every row `f l` and every partial derivative `(f l).pderiv j`): the raw evaluation is the cast of
the computed coefficient. It is the composite of `PolynomialFace.rawEval_eq_coeff_eval₂` over `ℂ`,
the coefficientwise embedding `GaussianRat[M] → ℂ[M]` and the correctness of `evalFin`
(`CompPoly.toAddMonoidAlgebra_evalFin`).
-/

namespace RadiiPolynomial.Certification.Fourier

open MvPolyBridge
open RadiiPolynomial.Fourier.PolynomialFace (rawEval rawEval_eq_coeff_eval₂)

/-- **The evaluation bridge**: at complex coefficient families `c i n = toC (pairCoeff (x i) n)` of
finitely supported Gaussian-rational data `x`, the raw convolution polynomial is the cast of the
exact finite evaluation, `rawEval P c n = toC (pairCoeff (P.evalFin ι x) n)` (every syntax `P`). -/
theorem rawEval_eq_toC_pairCoeff_evalFin {M : Type*} [AddCommGroup M] [DecidableEq M] {L : ℕ}
    (ι : ℚ →+* GaussianRat) (P : CompPoly L) (x : Fin L → FinCoeff M GaussianRat)
    {c : Fin L → M → ℂ} (hc : ∀ i n, c i n = toC (pairCoeff (x i) n)) (n : M) :
    rawEval P c n = toC (pairCoeff (P.evalFin ι x) n) := by
  let Φ := AddMonoidAlgebra.mapRingHom M (GaussianRat.toComplex : GaussianRat →+* ℂ)
  have hΦ (F : FinCoeff M GaussianRat) (k : M) :
      toC (pairCoeff F k) = (Φ F.toAddMonoidAlgebra).coeff k := by
    rw [AddMonoidAlgebra.coeff_mapRingHom, FinCoeff.coeff_toAddMonoidAlgebra, pairCoeff, toC_ofG]
    rfl
  rw [rawEval_eq_coeff_eval₂ (Rat.castHom ℂ) P (fun i => Φ (x i).toAddMonoidAlgebra)
      (fun i k => (hc i k).trans (hΦ _ _)) n, hΦ, CompPoly.toAddMonoidAlgebra_evalFin,
    MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (Φ.comp (AddMonoidAlgebra.singleZeroRingHom.comp ι))
      (AddMonoidAlgebra.singleZeroRingHom.comp (Rat.castHom ℂ))]
  rfl

end RadiiPolynomial.Certification.Fourier
