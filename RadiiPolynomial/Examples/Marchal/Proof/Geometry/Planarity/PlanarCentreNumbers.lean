import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterState

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open scoped BigOperators

/-- Evaluation at theta=0 adds all parameter coefficients, without alternating signs. -/
def planarCenterInt (j : Fin 10) (k : ℤ) : ℤ×ℤ :=
  (List.finRange 41).foldl (init:=(0,0)) fun a n =>
    let c := center j.val k ((n.val:ℤ)-20)
    (a.1+c.1,a.2+c.2)

def planarCentreLane (j : Fin 10) : ℕ :=
  ∑ k ∈ Finset.Icc (-70:ℤ) 70,
    11^k.natAbs*10^(70-k.natAbs)*
      ((planarCenterInt j k).1.natAbs+(planarCenterInt j k).2.natAbs)

def planarCentreTotal : ℕ := planarCentreLane 1+planarCentreLane 3+planarCentreLane 6

theorem planarCentre_check : 2*10^15*planarCentreTotal < scaleNat*10^70 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
