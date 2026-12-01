import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid0
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid1
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid2
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid3
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid4
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid5
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid6
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid7
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.Grid8

/-! The prechecked compact inverse is interchangeable with the direct
archival rounding in the numerical verifier. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def actualGridTables : Array (Array (ℤ×ℤ)) :=
  #[grid0,grid1,grid2,grid3,grid4,grid5,grid6,grid7,grid8]

theorem actualGridTables_eq (g : Fin 9) :
    actualGridTables[g.val]! = scaleInverseGrid (sourceGroups[g.val]!).2.2 := by
  fin_cases g
  · exact grid0_sound
  · exact grid1_sound
  · exact grid2_sound
  · exact grid3_sound
  · exact grid4_sound
  · exact grid5_sound
  · exact grid6_sound
  · exact grid7_sound
  · exact grid8_sound

def checkedInversePacked : Array (Array PackedComplex) :=
  let tables := actualGridTables
  Array.ofFn fun r : Fin activeRows =>
    let row := tables[r.val/32]!
    Array.ofFn fun j : Fin activeRows => directGridPacked row (r.val%32) j.val

theorem checkedInversePacked_eq : checkedInversePacked = inversePackedArray := by
  have h :
      (fun (r : Fin activeRows) =>
        Array.ofFn fun j : Fin activeRows =>
          directGridPacked actualGridTables[r.val/32]! (r.val%32) j.val) =
      (fun (r : Fin activeRows) =>
        Array.ofFn fun j : Fin activeRows =>
          packedInverse (sourceGroups[r.val/32]!).2.2 (r.val%32) j.val) := by
    funext r
    have hr := r.isLt
    change r.val < 286 at hr
    have hg : r.val/32 < 9 := by omega
    rw [actualGridTables_eq ⟨_,hg⟩]
    simp only [directGridPacked_eq]
  exact congrArg (fun f : Fin activeRows → Array PackedComplex => Array.ofFn f) h

def checkedShard (start count : ℕ) (text : String) : Bool :=
  let A := checkedInversePacked
  let table := readShard start count text
  (List.range count).all fun localColumn =>
    let q := start+localColumn
    let (room,n) := packedColumnBudget A (packedShardInput table localColumn) q
    room && decide (4*n*headWeightDenom ≤ returnGrid^2*nearWeightNum q)

theorem checkedShard_eq (s n : ℕ) (t : String) :
    checkedShard s n t = shardCheck s n t := by
  unfold checkedShard shardCheck
  rw [checkedInversePacked_eq]

end RadiiPolynomial.Examples.Marchal.Internal.Validation
