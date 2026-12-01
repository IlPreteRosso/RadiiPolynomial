import RadiiPolynomial.Examples.Marchal.Proof.Center.CenterState
import Mathlib.Data.Nat.Sqrt

/-! Exact arithmetic for the seventeen parameter nodes used in the
distance-sign estimate. The arrays are computed from the regenerated
centre coefficients. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open scoped BigOperators

def chebConstant : Array ℤ :=
  Array.ofFn fun j : Fin 21 => if j=0 then 1 else 0

def chebLinear : Array ℤ :=
  Array.ofFn fun j : Fin 21 => if j=1 then 1 else 0

def nextCheb (a b : Array ℤ) : Array ℤ :=
  Array.ofFn fun j : Fin 21 =>
    (if 0<j.val then 2*a[j.val-1]! else 0)-b[j.val]!

def chebPair : ℕ → Array ℤ×Array ℤ
  | 0 => (chebLinear,chebConstant)
  | n+1 =>
    let p := chebPair n
    (nextCheb p.1 p.2,p.1)

def chebMonomials : Array (Array ℤ) :=
  Array.ofFn fun n : Fin 21 => (chebPair n.val).2

def distanceMonomials : Array (Array (ℤ×ℤ)) :=
  let table := chebMonomials
  Array.ofFn fun k : Fin 71 =>
    Array.ofFn fun m : Fin 21 =>
      (List.finRange 21).foldl (init:=(0,0)) fun (a,b) n =>
        let (x,y) := center 9 k.val n.val
        let c := (if n.val=0 then (1:ℤ) else 2)*(table[n.val]!)[m.val]!
        (a+c*x,b+c*y)

def distanceGridValue (a : Array (Array (ℤ×ℤ))) (j : ℤ) (k : Fin 71) : ℤ×ℤ :=
  (List.finRange 21).foldl (init:=(0,0)) fun (x,y) m =>
    let p := (a[k.val]!)[m.val]!
    let c := j^m.val*8^(20-m.val)
    (x+p.1*c,y+p.2*c)

def gaussNormUpper (p : ℤ×ℤ) : ℕ :=
  let n := p.1.natAbs^2+p.2.natAbs^2
  let r := n.sqrt
  if r^2=n then r else r+1

def distanceGridLower (a : Array (Array (ℤ×ℤ))) (j : ℤ) : ℤ :=
  let l := (List.finRange 71).filter (fun k => k.val≠0)
  let cost := l.foldl (init:=0) fun s k => s+gaussNormUpper (distanceGridValue a j k)
  (distanceGridValue a j 0).1-2*(cost:ℤ)

def distanceModeSlopeNat (k : Fin 71) : ℕ :=
  ∑ m : Fin 21,
    let p := (distanceMonomials[k.val]!)[m.val]!
    m.val*(p.1.natAbs+p.2.natAbs)

theorem distance_slope_sum_check :
    25*(distanceModeSlopeNat 0+2*(∑ k ∈ Finset.univ.filter (fun k : Fin 71 => k.val≠0),
      distanceModeSlopeNat k))<34*scaleNat := by native_decide

theorem distance_nodes_check :
    ∀ j : Fin 17,
      269*(scaleNat:ℤ)*8^20 <
        1000*distanceGridLower distanceMonomials ((j.val:ℤ)-8) := by native_decide

def markedCenterConjugate (i : Fin 10) (k : Fin 141) (n : Fin 41) : Prop :=
  let l : ℤ := (k.val:ℤ)-70
  let m : ℤ := (n.val:ℤ)-20
  let a := center i.val l m
  center i.val (-l) m=(a.1,-a.2)

instance (i : Fin 10) (k : Fin 141) (n : Fin 41) :
    Decidable (markedCenterConjugate i k n) := by
  unfold markedCenterConjugate
  infer_instance

theorem center_conjugate_check :
    ∀ i : Fin 10, ∀ k : Fin 141, ∀ n : Fin 41, markedCenterConjugate i k n := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
