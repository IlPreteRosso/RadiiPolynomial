import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterFibreReadback
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Roots

namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial Polynomial.Chebyshev
open scoped BigOperators

/-- Imaginary part of the k-th positive Fourier coefficient after a quarter turn.
The factor two accounts for the negative mode. Rows 4 and 5 are the normalized y,z lanes. -/
def turnInt (k : ℕ) (v : ℤ×ℤ) : ℤ :=
  match k%4 with | 0 => v.2 | 1 => v.1 | 2 => -v.2 | _ => -v.1

def rawAtZero (j : ℕ) (k : ℤ) : ℤ×ℤ := ∑ n:Fin 41,center j k ((n.val:ℤ)-20)
def sineTable (j:ℕ) : Array ℤ := Array.ofFn fun i:Fin 70 => 2*turnInt (i.val+1) (rawAtZero j (i.val+1:ℕ))
def sineY:=sineTable 4
def sineZ:=sineTable 5

/-- Coefficients of U_(n-1)(cos r) in the complex exponential basis. -/
def uEntry (n : ℕ) (k : ℤ) : Bool := k.natAbs<n && (k+(n:ℤ)-1)%2==0
def valueEntry (a:Array ℤ) (k:ℤ) : ℤ :=
  ∑ i:Fin 70, if uEntry (i.val+1) k then a[i.val]! else 0
def valueTable (a:Array ℤ) : Array ℤ := Array.ofFn fun i:Fin 139 => valueEntry a ((i.val:ℤ)-69)
def readValue (a:Array ℤ) (k:ℤ) : ℤ := if k.natAbs≤69 then a[(k+69).toNat]! else 0
def slopeTable (a:Array ℤ) : Array ℤ := Array.ofFn fun i:Fin 139 =>
  ∑ j:Fin 69, if uEntry (j.val+1) ((i.val:ℤ)-69) then 2*((j.val:ℤ)+1)*readValue a (j.val+1:ℕ) else 0
def wronskianTable : Array ℤ :=
  let y:=valueTable sineY
  let z:=valueTable sineZ
  let dy:=slopeTable y
  let dz:=slopeTable z
  Array.ofFn fun i:Fin 139 =>
    ∑ j:Fin 139, let k:ℤ:=(j.val:ℤ)-69
                 readValue y k*readValue dz (i.val-k)-readValue z k*readValue dy (i.val-k)

def wrCoefficient (i:Fin 139) : ℤ := (if i.val=0 then 1 else 2)*wronskianTable[i.val]!

structure RecPair where
  previous : ℤ
  value : ℤ
  previousSlope : ℤ
  slope : ℤ

def uPair (x:ℤ) : ℕ→RecPair
  | 0=>⟨0,1,0,0⟩
  | n+1=>let v:=uPair x n
         ⟨v.value,2*x*v.value-v.previous,v.slope,2*v.value+2*x*v.slope-v.previousSlope⟩

def tPair (x:ℤ) : ℕ→ℤ×ℤ
  | 0=>(x,1)
  | n+1=>let p:=tPair x n
         (p.2,2*x*p.2-p.1)

def centerChecks (a:Array ℤ) : Bool :=
  let H:=∑ i:Fin 70, (a[i.val]!).natAbs*(i.val+1)
  let D:=∑ i:Fin 70, (a[i.val]!).natAbs*(i.val+1)*((i.val+1)^2-1)
  decide (H≤2*scaleNat ∧ D≤12*scaleNat)

def witnessBudget (w:Fin 139→ℤ) (S:ℕ) : Prop :=
  5*(w 0 + ∑ i:Fin 138, |w i.succ|) ≤ -((S:ℤ)^2)
instance (w:Fin 139→ℤ) (S:ℕ) : Decidable (witnessBudget w S) := by unfold witnessBudget;infer_instance

def atNode (a:Array ℤ) (s:ℤ) : ℤ×ℤ :=
  ∑ i:Fin 70, let u:=uPair s i.val
              (a[i.val]!*u.value,a[i.val]!*u.slope)

def agrees (y z:Array ℤ) (w:Fin 139→ℤ) (s:ℤ) : Prop :=
  (atNode y s).1*(atNode z s).2-(atNode z s).1*(atNode y s).2=∑ i:Fin 139,w i*(tPair s i.val).2
instance (y z:Array ℤ) (w:Fin 139→ℤ) (s:ℤ) : Decidable (agrees y z w s) := by unfold agrees;infer_instance

theorem actual_shape_budget : centerChecks sineY ∧ centerChecks sineZ ∧ witnessBudget wrCoefficient scaleNat := by native_decide
theorem actual_shape_nodes : ∀ i:Fin 140, agrees sineY sineZ wrCoefficient i.val := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
