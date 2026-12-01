import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCatalogue
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailNumbers

/-! Select precisely the multiplier input lanes used by one numerical
derivative block. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

-- Select using cheap scalar metadata before constructing any multiplier array.
private def readCatalogue (i : Fin groupCount) : MultiplierTable :=
  match i.val with
  | 0 => group0
  | 1 => group1
  | 2 => group2
  | 3 => group3
  | 4 => group4
  | 5 => group5
  | 6 => group6
  | 7 => group7
  | 8 => group8
  | 9 => group9
  | 10 => group10
  | 11 => group11
  | 12 => group12
  | 13 => group13
  | 14 => group14
  | 15 => group15
  | 16 => group16
  | 17 => group17
  | 18 => group18
  | 19 => group19
  | 20 => group20
  | 21 => group21
  | 22 => group22
  | 23 => group23
  | 24 => group24
  | 25 => group25
  | 26 => group26
  | 27 => group27
  | 28 => group28
  | 29 => group29
  | 30 => group30
  | 31 => group31
  | 32 => group32
  | 33 => group33
  | 34 => group34
  | _ => group35

set_option maxRecDepth 4096 in
private theorem readCatalogue_eq (i : Fin groupCount) : readCatalogue i = catalogue i := by
  fin_cases i <;> rfl

def groupsInWindow (start count : ℕ) : List MultiplierTable :=
  let lanes := (List.range count).map fun q => (nearLayout[start+q]!).1
  ((List.finRange groupCount).filter fun i =>
    match inputRow (metadataAt i).1.2.2 with
    | none => false
    | some j => lanes.contains j).map readCatalogue

theorem groupsInWindow_eq (start count : ℕ) :
    groupsInWindow start count =
      (let lanes := (List.range count).map fun q => (nearLayout[start+q]!).1
       groupCatalogue.toList.filter fun g =>
         match inputRow g.factor with
         | none => false
         | some j => lanes.contains j) := by
  unfold groupsInWindow groupCatalogue
  rw [show readCatalogue = catalogue from funext readCatalogue_eq]
  simp only [Array.toList_ofFn,List.ofFn_eq_map,List.filter_map]
  congr 1

theorem wholeFarTail : farTailCheck groupCatalogue.toList = true := by native_decide

def nearWindowTailCheck (s n : ℕ) := nearTailCheck (groupsInWindow s n) s n

end RadiiPolynomial.Examples.Marchal.Internal.Validation
