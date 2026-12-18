import RadiiPolynomial.Algebra.Polynomial.CompPoly.Convolution
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Finite

/-!
# Raw convolution evaluation at finitely supported data

On an additive commutative group of indices `M`, the totalized ring convolution `⋆ᵣ₊` of the
coefficient functions of two elements of the monoid algebra `𝕜[M]` is the coefficient function of
their product (`addRingConvolution_coeff_eq_coeff_mul`; the unconditional sum has finite support).
Hence the raw convolution polynomial `PolynomialFace.rawEval P c`, at coefficient families `c i`
that are the coefficients of elements `y i` of `𝕜[M]`, is the coefficient function of the value of
`P.toMvPoly` at `y` in `𝕜[M]` (`PolynomialFace.rawEval_eq_coeff_eval₂`), for every syntax `P`.
With `CompPoly.toAddMonoidAlgebra_evalFin` this identifies `rawEval` at finitely supported data
with the exact finite evaluator `CompPoly.evalFin`.
-/

open scoped DiscreteConvolution
open MvPolyBridge

namespace RadiiPolynomial.DiscreteConvolution

/-- **The convolution of finitely supported coefficients is the product's coefficient**: over an
additive commutative group, `a.coeff ⋆ᵣ₊ b.coeff = (a * b).coeff` for `a b : R[M]`. -/
theorem addRingConvolution_coeff_eq_coeff_mul {M R : Type*} [AddCommGroup M] [Semiring R]
    [TopologicalSpace R] (a b : AddMonoidAlgebra R M) :
    (⇑a.coeff ⋆ᵣ₊ ⇑b.coeff) = ⇑(a * b).coeff := by
  funext n
  rw [addRingConvolution_apply_sub, coeff_mul_eq_sum_of_support_subset a b subset_rfl n]
  exact tsum_eq_sum fun k hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]

end RadiiPolynomial.DiscreteConvolution

namespace RadiiPolynomial.Fourier.PolynomialFace

private theorem singleZero_comp_apply {𝕜 M : Type*} [CommRing 𝕜] [AddCommMonoid M]
    (ι : ℚ →+* 𝕜) (r : ℚ) :
    (AddMonoidAlgebra.singleZeroRingHom.comp ι : ℚ →+* AddMonoidAlgebra 𝕜 M) r =
      AddMonoidAlgebra.single 0 (ι r) := rfl

variable {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜] {M : Type*}
  [AddCommGroup M] [DecidableEq M] {L : ℕ}

/-- **Raw convolution evaluation at finitely supported data**: if `c i` is the coefficient function
of `y i : 𝕜[M]`, then `rawEval P c n` is the coefficient at `n` of `P.toMvPoly` evaluated at `y`
in `𝕜[M]` (any ring map `ι : ℚ →+* 𝕜` for the constants; every syntax `P`). -/
theorem rawEval_eq_coeff_eval₂ (ι : ℚ →+* 𝕜) (P : CompPoly L) {c : Fin L → M → 𝕜}
    (y : Fin L → AddMonoidAlgebra 𝕜 M) (hc : ∀ i n, c i n = (y i).coeff n) (n : M) :
    rawEval P c n =
      (MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp ι) y P.toMvPoly).coeff n := by
  obtain rfl : c = fun i => ⇑(y i).coeff := funext fun i => funext (hc i)
  revert n
  rw [← funext_iff]
  induction P with
  | C r =>
    rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_C, singleZero_comp_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_pi_single,
      Subsingleton.elim ι ((algebraMap ℝ 𝕜).comp (Rat.castHom ℝ))]
    rfl
  | X i => rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_X]
  | add P Q ihP ihQ => rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_add,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, ihP, ihQ]
  | sub P Q ihP ihQ => rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_sub,
      AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, ihP, ihQ]
  | mul P Q ihP ihQ => rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_mul, ihP, ihQ,
      DiscreteConvolution.addRingConvolution_coeff_eq_coeff_mul]
  | neg P ih => rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_neg,
      AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, ih]
  | smul r P ih =>
    rw [rawEval, CompPoly.toMvPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ih]
    funext n
    rw [Pi.smul_apply, smul_eq_mul, singleZero_comp_apply, AddMonoidAlgebra.coeff_single_zero_mul,
      Subsingleton.elim ι ((algebraMap ℝ 𝕜).comp (Rat.castHom ℝ))]
    rfl

end RadiiPolynomial.Fourier.PolynomialFace
