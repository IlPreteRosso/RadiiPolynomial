import RadiiPolynomial.Analysis.NormedAlgebra.FinCoeff
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.ComplexEvaluation

/-!
# A stored Chebyshev row against a polynomial in stored rows

A one-sided row `a₀, …, aₙ` of rational numbers stands for the function
`chebSum a n t = a₀ + 2 ∑_(k = 1)^n aₖ Tₖ(t)`. This is the storage convention of `l1Chebyshev.eval`
and of the centre of a Chebyshev initial value problem (`ChebyshevData.eval_abar_eq_sum`): the row
holds `aₖ`, and the factor `2` is in the function.

* `chebRow a n`: the same row as a finite list of atoms on `ℤ`, with `aₖ` at `k` and at `-k`.
* `abs_chebSum_sub_evalBanach_le`: on `[-1, 1]` the difference between the function of a row and a
  polynomial in the functions of `L` rows is at most the `ℓ¹` mass of the same expression in the
  finite lists. The products are computed exactly; no mode is truncated.

The proof reads the lists at the character `k ↦ exp (i k θ)`, `t = cos θ`, of modulus one.
-/

namespace RadiiPolynomial

open MvPolyBridge

/-- The function `a₀ + 2 ∑_(k = 1)^n aₖ Tₖ(t)` of a one-sided row of rational numbers. -/
noncomputable def chebSum (a : ℕ → ℚ) (n : ℕ) (t : ℝ) : ℝ :=
  a 0 + 2 * ∑ k ∈ Finset.range n,
    (a (k + 1) : ℝ) * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t

/-- The row `a₀, …, aₙ` as a list of atoms on `ℤ`, with the coefficient `aₖ` at `k` and at `-k`. -/
def chebRow (a : ℕ → ℚ) : ℕ → FinCoeff ℤ ℚ
  | 0 => FinCoeff.const (a 0)
  | n + 1 => chebRow a n + ⟨[(((n + 1 : ℕ) : ℤ), a (n + 1)), (-((n + 1 : ℕ) : ℤ), a (n + 1))]⟩

/-- The circle character as a homomorphism. -/
private noncomputable def circleHom (θ : ℝ) : Multiplicative ℤ →* ℂ where
  toFun k := circleChar θ k.toAdd
  map_one' := circleChar_zero θ
  map_mul' _ _ := circleChar_add θ _ _

/-- The list of a row, read at the character of angle `θ`, is the function of the row at `cos θ`. -/
private theorem decode_chebRow (θ : ℝ) (a : ℕ → ℚ) (n : ℕ) :
    FinCoeff.decode (circleHom θ) (chebRow a n) = (chebSum a n (Real.cos θ) : ℂ) := by
  have hD := FinCoeff.exactDecoder (circleHom θ)
  induction n with
  | zero => exact (hD.constant (a 0)).trans (by simp [chebSum])
  | succ n ih =>
    refine (hD.add _ _).trans ?_
    have h : circleHom θ (Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ)) +
        circleHom θ (Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ))) =
          2 * chebTComplex ((n + 1 : ℕ) : ℤ) (Real.cos θ) := circleChar_add_neg θ _
    rw [ih, FinCoeff.decode_cons, FinCoeff.decode_cons, FinCoeff.decode_nil, add_zero, ← smul_add,
      h, chebSum, chebSum, Finset.sum_range_succ, chebTComplex, Complex.real_smul]
    push_cast
    ring

/-- **A row against a polynomial in other rows.** For `|t| ≤ 1`, the function of the row `a` and the
polynomial `P` in the functions of the rows `b 0, …, b (L - 1)` differ by at most the mass, with
weight one, of `a - P(b)` computed in the finite lists. The right side is a rational number that is
evaluated exactly. -/
theorem abs_chebSum_sub_evalBanach_le {L : ℕ} (a : ℕ → ℚ) (n : ℕ) (P : CompPoly L)
    (b : Fin L → ℕ → ℚ) (m : Fin L → ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |chebSum a n t - P.evalBanach fun i => chebSum (b i) (m i) t| ≤
      (chebRow a n - P.evalWith FinCoeff.ops fun i => chebRow (b i) (m i)).mass fun _ => 1 := by
  have hD := FinCoeff.exactDecoder (circleHom (Real.arccos t))
  have h := FinCoeff.norm_decode_le_mass (circleHom (Real.arccos t))
    (chebRow a n - P.evalWith FinCoeff.ops fun i => chebRow (b i) (m i)) (fun _ => 1) fun _ _ =>
      (norm_circleChar _ _).le.trans_eq Rat.cast_one.symm
  have e : FinCoeff.decode (circleHom (Real.arccos t))
      (chebRow a n - P.evalWith FinCoeff.ops fun i => chebRow (b i) (m i)) = _ := hD.sub _ _
  have e' : (P.evalBanach fun i => (chebSum (b i) (m i) t : ℂ)) =
      ((P.evalBanach fun i => chebSum (b i) (m i) t : ℝ) : ℂ) :=
    (CompPoly.map_evalBanach (Algebra.ofId ℝ ℂ) P _).symm
  simp only [hD.evalWith, decode_chebRow, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2] at e
  rwa [e, e', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

end RadiiPolynomial
