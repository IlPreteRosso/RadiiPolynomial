import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleData

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.BalancedDigits

import Mathlib.Data.Rat.Floor

/-! Packed exact arithmetic for sampled finite homological inverses. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

abbrev Width := Fin 201
abbrev Key := Fin 603

def qDen : ℕ := 2^32
def workBits : ℕ := 192
def radix : ℤ := 2^workBits

def mode (i : ℕ) : ℤ := ((i/3:ℕ):ℤ)-100
def key (i p : ℕ) : ℕ := 3*p+i

def intWeightScaled (k : ℤ) : ℚ := (massGrid:ℚ)*(103/100:ℚ)^k.natAbs
def upTable : Array ℕ := Array.ofFn fun k : Fin 601 => ⌈intWeightScaled ((k.val:ℤ)-300)⌉₊
def downTable : Array ℕ := Array.ofFn fun k : Fin 601 => ⌊intWeightScaled ((k.val:ℤ)-300)⌋₊
def up (k : ℤ) : ℕ := upTable[(k+300).toNat]!
def down (k : ℤ) : ℕ := downTable[(k+300).toNat]!

def exactCap (x : GI) : ℕ :=
  let c := x.re.natAbs^2+x.im.natAbs^2
  let s := Nat.sqrt c
  if s*s=c then s else s+1

def padColumn (c : List Entry) : Array GI :=
  c.foldl (fun a e => a.set! e.row ⟨e.re,e.im⟩) (Array.replicate 603 0)

def dense (c : Array (List Entry)) : Array (Array GI) := c.map padColumn
def entryAt (a : Array (Array GI)) (i j : ℕ) : GI := ((a[j]?.getD #[])[i]?.getD 0)

def opNumerator (v : Array GI) (i j : ℕ) (k : ℤ) : GI :=
  let s := (scale:ℤ)
  let x := fieldAt v 0 0 k
  let y := fieldAt v 0 1 k
  let z := fieldAt v 0 2 k
  let K : ℤ := if k=0 then 1 else 0
  if i=0 then (if j=0 then ⟨30*s*K,0⟩ else if j=1 then ⟨-30*s*K,0⟩ else 0)
  else if i=1 then
    (if j=0 then 3*z+⟨-84*s*K,0⟩ else if j=1 then ⟨3*s*K,0⟩ else 3*x)
  else (if j=0 then -3*y else if j=1 then -3*x else ⟨8*s*K,0⟩)

def packedTerm (v : List GI) : GI :=
  v.foldr (fun x a => x+(⟨radix,0⟩:GI)*a) 0

def packedKernel (v : Array GI) (i j : ℕ) : GI :=
  packedTerm ((List.range 201).map fun p => opNumerator v i j (100-(p:ℤ)))

def packedMatrixRow (a : Array (Array GI)) (i j : ℕ) : GI :=
  packedTerm ((List.range 201).map fun p => entryAt a i (key j p))

def productArray (a : Array (Array GI)) (v : Array GI) : Array (Array (Array GI)) :=
  let Kp := Array.ofFn fun i : Fin 9 => packedKernel v (i.val/3) (i.val%3)
  Array.ofFn fun i : Key =>
    let A : Array GI := Array.ofFn fun j : Fin 3 => packedMatrixRow a i.val j.val
    Array.ofFn fun j : Fin 3 =>
      let z := A[0]!*Kp[j.val]! + A[1]!*Kp[3+j.val]! + A[2]!*Kp[6+j.val]!
      let xr := (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed.digits radix z.re 401).toArray
      let xi := (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed.digits radix z.im 401).toArray
      Array.ofFn fun p : Width => (⟨xr[p.val+100]!,xi[p.val+100]!⟩:GI)

def productAt (P : Array (Array (Array GI))) (i j : ℕ) : GI :=
  ((P[i]?.getD #[])[j%3]?.getD #[])[j/3]?.getD 0

def exactDefect (P : Array (Array (Array GI))) (a : Array (Array GI))
    (v : Array GI) (n : ℕ) (i j : Key) : GI :=
  let d : GI := ⟨3*(n:ℤ)*exponent v,3*mode j.val*frequency v⟩
  let I : GI := if i=j then ⟨3*(qDen:ℤ)*(scale:ℤ),0⟩ else 0
  productAt P i.val j.val+entryAt a i.val j.val*d-I

def headMasses (a : Array (Array GI)) (v : Array GI) (n : ℕ) : Array ℕ :=
  let P := productArray a v
  Array.ofFn fun j : Key => ∑ i : Key,
    let e := exactDefect P a v n i j
    up (mode i.val)*(e.re.natAbs+e.im.natAbs)

def finiteHeadMassRatio (data : Array ℕ) (j : Key) : ℚ :=
  (data[j.val]!:ℚ)/(down (mode j.val)*3*scale*qDen:Nat)

def sampleAB2 : Array (Array GI) :=
  dense ((readChunks 603 #[(include_str "data"/"AB-2.b64")]).getD #[])

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
