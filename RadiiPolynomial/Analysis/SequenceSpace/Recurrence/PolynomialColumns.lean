import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Polynomial
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Columns

/-!
# Readback of the signed linearization columns

For each fixed output, the product coordinates satisfy the two generator
actions because multiplication by X can act on either input. Uniqueness
of the row recurrence identifies them before any norm or sign test.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence.Linearization

open Polynomial

/-- The finite recurrence computes the exact polynomial product coordinates. -/
theorem coeff_eq_repr (c : ℕ → ℝ) (h0 : c 0 = 0) (hc : ∀ n, 1 - c n ≠ 0) (i j k : ℕ) :
    coeff c i j k = (polyBasis c hc).repr (poly c i * poly c j) k := by
  let b := polyBasis c hc
  let J : (ℕ → ℝ) → ℕ → ℝ := fun u m => (1 - c m) * u (m+1) + c m * u (m-1)
  have step (n : ℕ) : (1 - c n) • b (n+1) + c n • b (n-1) = X * b n :=
    polyBasis_step c hc h0 n
  suffices h : (fun m => coeff c i m k) = (fun m => b.repr (b i * b m) k) by
    simpa only [b, polyBasis_apply] using congrFun h j
  apply eq_of_recurrence hc (fun n m => coeff c n m k)
    (fun n m => b.repr (b n * b m) k) J _ _ _ i
  · funext m
    rw [coeff_zero, show b 0 = 1 from polyBasis_zero c hc, one_mul, b.repr_self_apply]
    simp [eq_comm]
  · intro n
    funext m
    exact coeff_step c hc n m k
  · intro n
    funext m
    have move :
        ((1 - c n) • b (n+1) + c n • b (n-1)) * b m =
        b n * ((1 - c m) • b (m+1) + c m • b (m-1)) := by
      rw [step, step, mul_assoc, mul_left_comm]
    simpa only [J, Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      using congrArg (fun p => b.repr p k) move

end RadiiPolynomial.Recurrence.Linearization
