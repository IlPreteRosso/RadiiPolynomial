import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ReferenceCharts

/-! Concrete Fourier–Taylor error budgets. The reference data use the
very same collapsed trace amplitudes as the matching problem. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

private def pair (s : String) : GI :=
  match s.splitOn " " with
  | [re,im] => ⟨re.toInt?.getD 0,im.toInt?.getD 0⟩
  | _ => 0

private def rational (s : String) : ℚ :=
  match s.splitOn "//" with
  | [a,b] => ((a.toInt?.getD 0):ℚ)/(b.toNat?.getD 1:Nat)
  | _ => 0

def chartData : Label → Array GI
  | .ab => ((include_str "data"/"AB-chart.txt").splitOn "\n").toArray.map pair
  | .aab => ((include_str "data"/"AAB-chart.txt").splitOn "\n").toArray.map pair

def refData : Label → Array GI
  | .ab => ((include_str "data"/"AB-ref.txt").splitOn "\n").toArray.map pair
  | .aab => ((include_str "data"/"AAB-ref.txt").splitOn "\n").toArray.map pair

def boundData : Label → Array ℚ
  | .ab => ((include_str "data"/"AB-bounds.txt").splitOn "\n").toArray.map rational
  | .aab => ((include_str "data"/"AAB-bounds.txt").splitOn "\n").toArray.map rational

def cutoff : Label → ℕ | .ab => 78 | .aab => 22

def returnCap (o : Label) (n : ℕ) : ℚ := (boundData o)[n+2]!
def tailCap (o : Label) : ℚ := (boundData o)[0]!
def tailRadius (o : Label) : ℚ := (boundData o)[1]!
def errorCap (o : Label) (n : ℕ) : ℚ := (boundData o)[n+cutoff o+3]!

def approx (a : Array GI) (n j : ℕ) (k : ℤ) : GI :=
  if k.natAbs≤100 then a[n*603+key j (k+100).toNat]?.getD 0 else 0

def baseNumerator (w l : ℤ) (a : Array GI) (n j : ℕ) (k : ℤ) : GI :=
  let s := (scale:ℤ)
  let x := approx a n 0 k
  let y := approx a n 1 k
  let z := approx a n 2 k
  let p : GI := ⟨(n:ℤ)*l,k*w⟩
  if j=0 then 3*((p+⟨10*s,0⟩)*x-⟨10*s,0⟩*y)
  else if j=1 then 3*((p+⟨s,0⟩)*y-⟨28*s,0⟩*x)
  else (3*p+⟨8*s,0⟩)*z

def chartPacked (a : Array GI) (j : ℕ) : GI :=
  let R := (⟨radix^401,0⟩:GI)
  (List.range 23).foldr (fun n z =>
    packedTerm ((List.range 201).map fun k => approx a n j ((k:ℤ)-100)) + R*z) 0

def productValues (a : Array GI) (j : ℕ) : Array GI :=
  let z := chartPacked a 0*chartPacked a j
  let re := (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed.digits radix z.re (45*401)).toArray
  let im := (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed.digits radix z.im (45*401)).toArray
  Array.ofFn fun i : Fin (45*401) => ⟨re[i.val]!,im[i.val]!⟩

def residual (v : Array GI) (a : Array GI) (P Q : Array GI) (n j : ℕ) (k : Fin 401) : GI :=
  let lin := if n≤22 then baseNumerator (frequency v) (exponent v) a n j ((k.val:ℤ)-200) else 0
  let p := n*401+k.val
  lin + (if j=0 then 0 else if j=1 then 3*P[p]! else -3*Q[p]!)

def residualBudgets (o : Label) : Array ℚ :=
  let a := chartData o
  let v := center o
  let P := productValues a 2
  let Q := productValues a 1
  Array.ofFn fun n : Fin 45 =>
    (∑ k : Fin 401, ∑ j : Fin 3,
      up ((k.val:ℤ)-200)*exactCap (residual v a P Q n.val j.val k):ℕ) / (3*massGrid*scale^2:ℕ)

def masses (o : Label) (m : ℕ) : Array ℚ :=
  Array.ofFn fun n : Fin 23 => (∑ k : Width, ∑ j : Fin 3,
    up ((k.val:ℤ)-100)*(((k.val:ℤ)-100).natAbs)^m*
      exactCap (approx (chartData o) n.val j.val ((k.val:ℤ)-100)):ℕ)/(massGrid*scale:ℕ)

def centeredDifference (o : Label) : ℚ :=
  (∑ k : Fin 601, ∑ j : Fin 3,
    let m := (k.val:ℤ)-300
    let a := ∑ n : Fin 23, (if o == .ab && n.val % 2 == 1 then -(approx (chartData o) n.val j.val m) else approx (chartData o) n.val j.val m)
    up m*exactCap (a-(refData o)[key j.val k.val]!) : ℕ)/(massGrid*scale:ℕ)

def refMoment (o : Label) (s : ℕ) : ℚ :=
  (∑ k : Fin 601, ∑ j : Fin 3,
    (((k.val:ℤ)-300).natAbs)^s*exactCap ((refData o)[key j.val k.val]!) : ℕ)/scale

def boundary : Label→RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.Boundary | .ab => 0 | .aab => 1

def oldFrequencyLow (o : Label) : ℚ := 2*RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.piBox.lo/RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ (boundary o)
def oldFrequencyHigh (o : Label) : ℚ := 2*RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.piBox.hi/RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ (boundary o)
def actualReferenceFrequency (o : Label) : ℚ := (frequency (center o):ℚ)/scale

def frequencyGap (o : Label) : ℚ :=
  rho o+max |actualReferenceFrequency o-oldFrequencyLow o|
    |actualReferenceFrequency o-oldFrequencyHigh o|

def coeffError (o : Label) : ℚ :=
  (∑ n ∈ Finset.range (cutoff o+1),errorCap o n)+tailRadius o+centeredDifference o

def valueBudget (o : Label) : ℚ :=
  coeffError o+frequencyGap o*refMoment o 1

def derivativeBudget (o : Label) : ℚ :=
  (|actualReferenceFrequency o|+rho o)*coeffError o/(3/100)+
    frequencyGap o*(refMoment o 1+oldFrequencyHigh o*refMoment o 2)

def allowedValue (o : Label) : ℚ := match o with | .ab => 1002/10^12 | .aab => 751/10^12
def allowedDerivative (o : Label) : ℚ := match o with | .ab => 1343/10^10 | .aab => 544/10^10

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
