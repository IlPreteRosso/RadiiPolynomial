import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleJacobian

/-! Exhaustive column tests for the middle Fourier modes, the weak-source
finite return, and the analytic tail numerator. The sparse finite inverse is
the same decoded matrix as in the finite defect calculation. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

def Joff (v : Array GI) (n j b c : Nat) (m : Int) : GI := Id.run do
  let mut z := if n=b && m=0 then (linearEntry c j : GI)*(scale:GI) else 0
  if n ≤ b then
    if c=1 && j=0 then z:=z+6*fieldAt v (b-n) 2 m
    if c=1 && j=2 then z:=z+6*fieldAt v (b-n) 0 m
    if c=2 && j=0 then z:=z-6*fieldAt v (b-n) 1 m
    if c=2 && j=1 then z:=z-6*fieldAt v (b-n) 0 m
  return z

def capA (w : Array Nat) (xs : List Entry) : Nat :=
  (xs.map fun e => w[e.row]! * ceilMod (gaussian e)).sum

def nearThousand : Label → Nat | .ab => 143 | .aab => 311
def weakC : Label → Nat | .ab => 21 | .aab => 42

structure Window where
  caps : Array Nat
  upper : Array Nat
  lower : Array Nat
  freq : Nat

def Window.up (w : Window) (k : Int) := w.upper[(k+300).toNat]!
def Window.dn (w : Window) (k : Int) := w.lower[(k+300).toNat]!

def windowData (o : Label) : Window := Id.run do
  let wu:=Array.ofFn fun i : Fin dim => weightUp (headK i.val)
  let c:=(packetColumns dim (chunks o)).map (capA wu)
  let up:=Array.ofFn fun i : Fin 601 => weightUp ((i.val:Int)-300)
  let lo:=Array.ofFn fun i : Fin 601 => weightDown ((i.val:Int)-300)
  return ⟨c,up,lo,(frequency (center o)).toNat⟩

def weakTest (w : Window) (cap : Nat) : Bool :=
  (List.range dim).all fun i =>
    decide (w.caps[i]! * max 1 (headK i).natAbs ≤ cap*inverseDen*w.dn (headK i))

structure Interaction where
  n : Nat
  component : Nat
  shift : Int
  mag : Nat

def stencil (v : Array GI) (n j : Nat) : Array Interaction := Id.run do
  let mut result := #[]
  for b in [n:2] do
    for l in [:201] do
      let m:=(l:Int)-100
      for c in [:3] do
        let z:=Joff v n j b c m
        if z != 0 then result:=result.push ⟨b,c,m,ceilMod z⟩
  return result

def farTest (w : Window) (t : Array Interaction) (cap : Nat) : Bool :=
  let mass:=(t.toList.map fun e => w.up e.shift * e.mag).sum
  decide (1000*mass*scale ≤ cap*massGrid*jacDen*101*w.freq)

def nearTest (w : Window) (t : Array Interaction) (cap : Nat) (k : Int) : Bool := Id.run do
  let mut head:=0
  let mut tail:=0
  for e in t do
    let p:=k+e.shift
    if 100<p.natAbs then
      tail:=tail+w.up p*e.mag
    else if 100<k.natAbs then
      head:=head+w.caps[sourceIndex e.n e.component p]!*e.mag
  return decide (1000*(head*101*w.freq+tail*scale*inverseDen) ≤
      cap*w.dn k*jacDen*inverseDen*101*w.freq)

def windowChecks (o : Label) : Bool :=
  let w:=windowData o
  let v:=center o
  weakTest w (weakC o) &&
    (List.range 2).all fun n => (List.range 3).all fun j =>
      let t:=stencil v n j
      farTest w t (nearThousand o) &&
        (List.range 401).all fun (i : Nat) => nearTest w t (nearThousand o) ((i:Int)-200)

theorem ab_windows : windowChecks .ab = true := by native_decide
theorem aab_windows : windowChecks .aab = true := by native_decide
theorem both_windows (o : Label) : windowChecks o = true := by
  cases o with | ab => exact ab_windows | aab => exact aab_windows

theorem window_gates (o : Label) (n : Fin 2) (j : Fin 3) :
    weakTest (windowData o) (weakC o) = true ∧
    farTest (windowData o) (stencil (center o) n j) (nearThousand o) = true ∧
    ∀ k : Int, k.natAbs ≤ 200 →
      nearTest (windowData o) (stencil (center o) n j) (nearThousand o) k = true := by
  have hw := both_windows o
  unfold windowChecks at hw
  rw [Bool.and_eq_true] at hw
  obtain ⟨wa,all⟩ := hw
  have hn := List.all_eq_true.mp all n.val (List.mem_range.mpr n.isLt)
  have hh := List.all_eq_true.mp hn j.val (List.mem_range.mpr j.isLt)
  rw [Bool.and_eq_true] at hh
  obtain ⟨far,near⟩ := hh
  refine ⟨wa,far,?_⟩
  intro k hk
  have hi : (k+200).toNat < 401 := by omega
  have e := List.all_eq_true.mp near (k+200).toNat (List.mem_range.mpr hi)
  have he : (((k+200).toNat:Int)-200) = k := by omega
  simpa only [he] using e

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
