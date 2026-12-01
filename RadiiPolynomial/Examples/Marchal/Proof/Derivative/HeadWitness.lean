import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NumericalHead

/-! The rounded derivative input matrix is read back from exact signed
multiplier coefficients and the marked time direction of each column. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def inputRow : Factor → Option (Fin 10)
  | .state j => some j
  | .reflected j => some j
  | .delay _ j => some j
  | .frequency => none

def isSine (j : Fin 10) : Bool := decide (j=4 ∨ j=6 ∨ j=8)

def directionAtoms (j : Fin 10) (k : ℤ) : List (ℤ×(ℤ×ℤ)) :=
  if isSine j then [(k,(0,-1)),(-k,(0,1))]
  else if 3≤j.val ∧ j.val≤8 ∧ k≠0 then [(k,(1,0)),(-k,(1,0))]
  else [(k,(1,0))]

def phaseNumerator (s k : ℤ) : (ℤ×ℤ)×ℕ :=
  let m := (s*k)%3
  if m=0 then ((0,0),1)
  else ((3*(scaleNat:ℤ), if m=1 then (sqrt3Num:ℤ) else -(sqrt3Num:ℤ)),2*scaleNat)

abbrev derivativeDenom : ℕ := 16*scaleNat^7

def selectedCoeff (g : MultiplierTable) (data : Array (ℤ×ℤ))
    (k l n : ℤ) : ℤ×ℤ :=
  match g.observation with
  | .identity => lookupCoefficient g data (l-k,n)
  | .atZero => if l=0 then lookupCoefficient g data (0,n) else (0,0)
  | .average => if l=0 ∧ k=0 then lookupCoefficient g data (0,n) else (0,0)

def groupContribution (g : MultiplierTable) (data : Array (ℤ×ℤ))
    (k l n : ℤ) (amplitude : ℤ×ℤ) : ℤ×ℤ :=
  let k' := match g.factor with | .reflected _ => -k | _ => k
  let (sym,d) := match g.factor with | .delay s _ => phaseNumerator s k | _ => ((1,0),1)
  let factor := (derivativeDenom/(d*g.den):ℕ)
  let (a,b) := packedMul (packedMul amplitude sym) (selectedCoeff g data k' l n)
  ((factor:ℤ)*a,(factor:ℤ)*b)

def principalTarget (j : Fin 10) : Option (Fin 10) :=
  if j.val<3 then none else
    if j.val<6 then some (j+3) else
      if j.val<9 then some (j-3) else some j

def principalContribution (j i : Fin 10) (k l n : ℤ) (amplitude : ℤ×ℤ) : ℤ×ℤ :=
  if principalTarget j=some i ∧ l=k ∧ n=0 then
    packedMul (0,k*(derivativeDenom:ℤ)) amplitude
  else (0,0)

abbrev GroupArray := Array (List (MultiplierTable × Array (ℤ×ℤ)))

def bucketGroups (groups : List MultiplierTable) : GroupArray :=
  Array.ofFn fun i : Fin 100 =>
    (groups.filter fun g => match inputRow g.factor with
      | none => false
      | some source => decide (source.val*10+g.target.val=i.val)).map fun g => (g,g.read)

theorem bucketGroups_at (groups : List MultiplierTable) (source target : Fin 10) :
    (bucketGroups groups)[source.val*10+target.val]! =
      ((groups.filter fun g => decide (inputRow g.factor=some source ∧ g.target=target)).map
        fun g => (g,g.read)) := by
  have hb : source.val*10+target.val<100 := by have hs:=source.isLt; have ht:=target.isLt; omega
  unfold bucketGroups
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hb),Array.getElem_ofFn]
  apply congrArg (List.map (fun g : MultiplierTable => (g,g.read)))
  apply List.filter_congr
  intro g _
  rcases he : inputRow g.factor with _ | j
  · simp
  · have hr : j.val*10+g.target.val=source.val*10+target.val ↔ j=source ∧ g.target=target := by
      have hj := j.isLt
      have hg := g.target.isLt
      have hs := source.isLt
      have ht := target.isLt
      simp only [Fin.ext_iff]
      omega
    simp [hr]

def derivativeNumerator (groups : GroupArray) (input output : Fin 10 × ℤ) (n : ℤ) : ℤ×ℤ :=
  let (source,k) := input
  let (target,l) := output
  let data := groups[source.val*10+target.val]!
  let total := (directionAtoms source k).foldl (init := (0,0)) fun sum (mode,a) =>
    data.foldl (init := packedPlus sum (principalContribution source target mode l n a))
      fun z (g,c) => packedPlus z (groupContribution g c mode l n a)
  if isSine target then packedMul (0,1) total else total

def computedHeadEntry (groups : GroupArray) (column row n : ℕ) : ℤ×ℤ :=
  roundComplex (derivativeNumerator groups nearLayout[column]! layout[row]! (n:ℤ))
    derivativeDenom

def inputWitnessCheck (groups : List MultiplierTable) (start count : ℕ) (text : String) : Bool :=
  let records := bucketGroups groups
  let actual := readShard start count text
  (List.range count).all fun c =>
    (List.finRange activeRows).all fun j =>
      (List.range 101).all fun n =>
        computedHeadEntry records (start+c) j.val n == actual[(c*activeRows+j.val)*101+n]!

end RadiiPolynomial.Examples.Marchal.Internal.Validation
