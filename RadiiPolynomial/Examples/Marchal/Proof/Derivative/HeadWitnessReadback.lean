import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitness

/-! The input tables retain the exact signed parameter and time-reflection
identities before the compact grid is used. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

theorem inputWitness_at (groups : List MultiplierTable) (start count : ℕ) (text : String)
    (h : inputWitnessCheck groups start count text=true)
    {c : ℕ} (hc : c<count) (r : Fin activeRows) {n : ℕ} (hn : n<101) :
    computedHeadEntry (bucketGroups groups) (start+c) r.val n =
      (readShard start count text)[(c*activeRows+r.val)*101+n]! := by
  unfold inputWitnessCheck at h
  have hp := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  have hq := List.all_eq_true.mp hp r (by simp)
  exact beq_iff_eq.mp (List.all_eq_true.mp hq n (List.mem_range.mpr hn))

def pairNegate (a : ℤ×ℤ) : ℤ×ℤ := (-a.1,-a.2)

def reflectedEntry (j : Fin 10) (z : ℤ×ℤ) : ℤ×ℤ :=
  if isSine j then pairNegate z else z

end RadiiPolynomial.Examples.Marchal.Internal.Validation
