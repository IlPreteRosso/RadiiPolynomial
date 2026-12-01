import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitness

/-! Exact scalar checks for the returned tail on near columns and
the grouped modewise bound on all far input frequencies. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def cachedWeights : Array ℚ :=
  Array.ofFn (fun k : Fin 491 => (11/10:ℚ)^k.val)

def phaseUpper (arg : Factor) (k : Option ℤ) : ℚ :=
  match arg with
  | .delay s _ => if (k.map (fun m => decide ((s*m)%3=0))).getD false then 0 else 2
  | _ => 1

abbrev ModeRecord := MultiplierTable × Array ℕ

def modeRecords (groups : List MultiplierTable) : List ModeRecord :=
  groups.map fun g => (g,readModeBudget g)

def modewiseTail (weights : Array ℚ) (g : MultiplierTable) (values : Array ℕ)
    (mode : ℤ) : ℚ :=
  let k := match g.factor with | .reflected _ => -mode | _ => mode
  let coeff := phaseUpper g.factor (some mode)
  if g.observation = .identity then
    let sum := (List.range (2*g.k+1)).foldl (init := (0:ℚ)) fun total (j:ℕ) =>
      let m := (j:ℤ)-g.k
      let n := (k+m).natAbs
      if 70<n then total + (values[j]!:ℚ)*weights[n]!/(n:ℚ) else total
    coeff*sum/((g.den:ℚ)*weights[k.natAbs]!)
  else 0

def nearTailBudget (weights : Array ℚ) (groups : List ModeRecord) (q : ℕ) : ℚ :=
  let (j,k) := nearLayout[q]!
  let atoms := directionAtoms j k
  let scaled := groups.foldl (init := (0:ℚ)) fun sum (g,data) =>
    if inputRow g.factor=some j then
      sum+(atoms.foldl (init := (0:ℚ)) fun r (m,_) => r+modewiseTail weights g data m)
    else sum
  scaled/(atoms.length:ℚ)

def nearTailCheck (groups : List MultiplierTable) (start count : ℕ) : Bool :=
  let w := cachedWeights
  let gs := modeRecords groups
  (List.range count).all fun i => decide (nearTailBudget w gs (start+i) ≤ 89/200)

def normalizedFar (weights : Array ℚ) (g : MultiplierTable) (data : Array ℕ) : ℚ×ℚ :=
  let s := phaseUpper g.factor none
  match g.observation with
  | .average => (0,0)
  | .atZero => (s*(data[0]!:ℚ)/((g.den:ℚ)*weights[141]!),0)
  | .identity =>
    (List.range (2*g.k+1)).foldl (init := (0,0)) fun (h,t) (idx:ℕ) =>
      let m := ((idx:ℤ)-g.k).natAbs
      let norm := s*(data[idx]!:ℚ)*weights[m]!/(g.den:ℚ)
      (h+(if 70<m then norm else 0), t+norm/(max 71 (141-m):ℕ))

def farBudget (weights : Array ℚ) (groups : List ModeRecord) (j : Fin 10) : ℚ :=
  let (h,t) := groups.foldl (init := (0,0)) fun (h,t) (g,data) =>
    if inputRow g.factor=some j then
      let (a,b) := normalizedFar weights g data
      (h+a,t+b)
    else (h,t)
  30*h+t

def farTailCheck (groups : List MultiplierTable) : Bool :=
  let w := cachedWeights
  let gs := modeRecords groups
  (List.range 7).all fun i => decide (farBudget w gs ⟨(i+3)%10,Nat.mod_lt _ (by decide)⟩ ≤ 13/40)

end RadiiPolynomial.Examples.Marchal.Internal.Validation
