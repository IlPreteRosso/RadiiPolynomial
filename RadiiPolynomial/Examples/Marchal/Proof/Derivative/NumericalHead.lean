import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactInverse

/-! The signed compact head verifier for any archived column shard. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial.PackedPolynomial

def nearLayout : Array (Fin 10×ℤ) :=
  let row (j : Fin 10) (f : ℕ → ℤ) (count : ℕ) :=
    (List.range count).map fun k => (j,f k)
  List.toArray (([(0,0),(1,0),(2,0)] : List (Fin 10×ℤ)) ++
    row 3 (fun k => 2*(k:ℤ)) 71 ++ row 4 (fun k => 2*(k:ℤ)+2) 70 ++
    row 5 (fun k => 2*(k:ℤ)+1) 70 ++ row 6 (fun k => 2*(k:ℤ)+2) 70 ++
    row 7 (fun k => 2*(k:ℤ)) 71 ++ row 8 (fun k => 2*(k:ℤ)+1) 70 ++
    row 9 (fun k => 2*(k:ℤ)-140) 141)

def nearWeightNum (column : ℕ) : ℕ :=
  let (j,k) := nearLayout[column]!
  let s := if j.val<3 ∨ j=9 ∨ k=0 then 1 else 2
  s*11^k.natAbs*10^(140-k.natAbs)

def PackedTerm.shift (j : ℕ) (a : PackedTerm) : PackedTerm :=
  ⟨a.digits <<< (digitBits*j),a.degree+j,a.room⟩

def evalTable (a : Array ℤ) (offset : ℕ) : ℕ → PackedTerm
  | 0 => PackedTerm.const (a[offset]?.getD 0)
  | d+1 => (evalTable a offset d).add ((evalTable a (offset+2^d) d).shift (2^d))

theorem evalTable_eq (a : Array ℤ) (offset depth : ℕ) :
    evalTable a offset depth = PackedTerm.ofExpr (table a offset depth) := by
  induction depth generalizing offset with
  | zero => simp only [evalTable,table]; rfl
  | succ d ih =>
    rw [evalTable,table,ih offset,ih (offset+2^d)]
    rfl

def packWitness (data : Array (ℤ×ℤ)) : PackedComplex :=
  ⟨evalTable (data.map Prod.fst) 0 (Nat.log2 data.size+1),
   evalTable (data.map Prod.snd) 0 (Nat.log2 data.size+1)⟩

theorem packWitness_eq (data : Array (ℤ×ℤ)) :
    packWitness data = PackedComplex.ofExpr (witnessExpr data) := by
  simp only [packWitness,evalTable_eq,witnessExpr,PackedComplex.ofExpr,expressionTable,Array.size_map]

def packedInverse (group : Array (ℤ×ℤ)) (r j : ℕ) : PackedComplex :=
  let a := Array.ofFn (fun n : Fin 41 =>
    roundComplex group[(r*activeRows+j)*21+((n.val:ℤ)-20).natAbs]! scaleNat)
  packWitness a

theorem packedInverse_eq (group : Array (ℤ×ℤ)) (r j : ℕ) :
    packedInverse group r j = PackedComplex.ofExpr (compactInverse group r j) := by
  unfold packedInverse compactInverse
  rw [packWitness_eq]

def inversePackedArray : Array (Array PackedComplex) :=
  let groups := sourceGroups
  Array.ofFn fun r : Fin activeRows =>
    let a := (groups[r.val/32]!).2.2
    Array.ofFn fun j : Fin activeRows => packedInverse a (r.val%32) j.val

def readShard (start count : ℕ) (text : String) : Array (ℤ×ℤ) :=
  (lines text).foldl (init := Array.replicate (count*activeRows*101) (0,0)) fun v l =>
    let cols := (l.splitOn "\t").toArray
    let c := cols[0]!.toNat?.getD 0-start
    let r := cols[1]!.toNat?.getD 0
    let n := cols[2]!.toNat?.getD 0
    v.set! ((c*activeRows+r)*101+n) (signHex cols[3]!,signHex cols[4]!)

def packedShardInput (table : Array (ℤ×ℤ)) (column : ℕ) : Array PackedComplex :=
  Array.ofFn fun r : Fin activeRows =>
    let coeff := Array.ofFn (fun n : Fin 201 =>
      table[((column*activeRows+r.val)*101)+((n.val:ℤ)-100).natAbs]!)
    packWitness coeff

def packedColumnBudget (A : Array (Array PackedComplex)) (D : Array PackedComplex)
    (column : ℕ) : Bool × ℕ :=
  let target := nearLayout[column]!
  (List.finRange activeRows).foldl (init := (true,0)) fun (valid,total) r =>
    let row := A[r.val]!
    let a := fun j : Fin activeRows => row[j.val]!
    let b := fun j : Fin activeRows => D[j.val]!
    let c := PackedComplex.ofExpr (identityOffset (decide (layout[r.val]! = target)))
    let p := packedDot a b c
    (valid && decide (hasRoom p),total+headWeightNum r.val*packedAxis 241 p)

def shardCheck (start count : ℕ) (text : String) : Bool :=
  let A := inversePackedArray
  let table := readShard start count text
  (List.range count).all fun localColumn =>
    let q := start+localColumn
    let (room,n) := packedColumnBudget A (packedShardInput table localColumn) q
    room && decide (4*n*headWeightDenom ≤ returnGrid^2*nearWeightNum q)

end RadiiPolynomial.Examples.Marchal.Internal.Validation
