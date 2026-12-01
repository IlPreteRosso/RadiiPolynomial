import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitnessReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers

/-! Check the two time coefficients that form each mirrored head entry.
Parameter parity is handled by the derivative covariance theorem. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def checkInputTimeReflection (A : GroupArray) (input output : Fin 10×ℤ) (n : ℕ) : Bool :=
  let (j,k) := output
  if 3 ≤ j.val ∧ j.val ≤ 8 ∧ k≠0 then
    derivativeNumerator A input (j,-k) (n:ℤ) ==
      reflectedEntry j (derivativeNumerator A input output (n:ℤ))
  else true

def inputReflectionCheck (groups : List MultiplierTable) (start count : ℕ) : Bool :=
  let records := bucketGroups groups
  (List.range count).all fun c =>
    (List.finRange activeRows).all fun r =>
      (List.range 101).all fun n =>
        checkInputTimeReflection records nearLayout[start+c]! layout[r.val]! n

theorem inputReflection_at (groups : List MultiplierTable) (start count : ℕ)
    (h : inputReflectionCheck groups start count=true)
    {c : ℕ} (hc : c<count) (r : Fin activeRows) {n : ℕ} (hn : n<101) :
    checkInputTimeReflection (bucketGroups groups) nearLayout[start+c]! layout[r.val]! n=true := by
  unfold inputReflectionCheck at h
  have hp := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  have hq := List.all_eq_true.mp hp r (by simp)
  exact List.all_eq_true.mp hq n (List.mem_range.mpr hn)

end RadiiPolynomial.Examples.Marchal.Internal.Validation
