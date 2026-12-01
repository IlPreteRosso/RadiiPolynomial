import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterState

/-! Exact endpoint enclosure for the regenerated centre at s = -1. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open scoped BigOperators

def endpointRadiusLo : ℕ := 1006652193026615326297170
def endpointRadiusHi : ℕ := endpointRadiusLo+1

theorem endpointRadiusLo_check : 3*endpointRadiusLo^6 ≤ scaleNat^6 := by native_decide
theorem endpointRadiusHi_check : scaleNat^6 < 3*endpointRadiusHi^6 := by native_decide

/-- The Chebyshev evaluation at -1 is an alternating integer sum. -/
def endpointCenterInt (j : Fin 10) (k : ℤ) : ℤ×ℤ :=
  (List.finRange 41).foldl (init:=(0,0)) fun (a,b) n =>
    let c := center j.val k ((n.val:ℤ)-20)
    let e : ℤ := if n.val%2=0 then 1 else -1
    (a+e*c.1,b+e*c.2)

/-- Integer encodings of the exact circular-orbit atoms, evaluated at a
dyadic endpoint of the radius bracket. Denominator is 2*scaleNat^2. -/
def endpointAtomInt (j : Fin 10) (k : ℤ) (r : ℕ) : ℤ×ℤ :=
  let S : ℤ := scaleNat
  let R : ℤ := r
  let e : ℤ := if 0≤k then 1 else -1
  match j.val with
  | 3 => if k.natAbs=2 then (R*S,0) else (0,0)
  | 4 => if k.natAbs=2 then (0,-e*R*S) else (0,0)
  | 5 => if k.natAbs=1 then (S^2,0) else (0,0)
  | 6 => if k.natAbs=2 then (0,2*e*R*S) else (0,0)
  | 7 => if k.natAbs=2 then (2*R*S,0) else (0,0)
  | 8 => if k.natAbs=1 then (0,e*S^2) else (0,0)
  | 9 => if k=0 then (2*R^2,0) else (0,0)
  | _ => (0,0)

def endpointAxisBox (c a b : ℤ) : ℕ :=
  max (c-a).natAbs (c-b).natAbs

def endpointModeBox (j : Fin 10) (k : ℤ) : ℕ :=
  let c := endpointCenterInt j k
  let a := endpointAtomInt j k endpointRadiusLo
  let b := endpointAtomInt j k endpointRadiusHi
  endpointAxisBox (2*(scaleNat:ℤ)*c.1) a.1 b.1+
    endpointAxisBox (2*(scaleNat:ℤ)*c.2) a.2 b.2

def endpointBoxNumerator : ℕ :=
  ∑ j : Fin 10, ∑ k ∈ Finset.Icc (-70:ℤ) 70,
    11^k.natAbs*10^(70-k.natAbs)*endpointModeBox j k

theorem endpointBox_check :
    10^16*endpointBoxNumerator < 5*(2*scaleNat^2)*10^70 := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
