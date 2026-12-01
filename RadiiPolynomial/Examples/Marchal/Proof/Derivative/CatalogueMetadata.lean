import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DerivativeTerms

/-! The lightweight catalogue metadata verifies coverage without loading
signed coefficient strings in the decision procedure. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

abbrev GroupKey := Fin 10 × Observation × Factor
abbrev fixtureCount : ℕ := 36

def metadata : Array (GroupKey×ℕ) := #[
  ⟨(2,.atZero,.state 0),0⟩,
  ⟨(9,.identity,.state 0),350⟩,
  ⟨(3,.identity,.state 1),0⟩,
  ⟨(9,.identity,.state 2),0⟩,
  ⟨(1,.average,.state 3),0⟩,
  ⟨(2,.atZero,.delay 1 3),0⟩,
  ⟨(3,.identity,.delay 1 3),210⟩,
  ⟨(3,.identity,.delay 2 3),210⟩,
  ⟨(3,.identity,.state 3),0⟩,
  ⟨(9,.identity,.delay 1 3),280⟩,
  ⟨(2,.atZero,.delay 1 4),0⟩,
  ⟨(4,.identity,.delay 1 4),210⟩,
  ⟨(4,.identity,.delay 2 4),210⟩,
  ⟨(4,.identity,.state 4),0⟩,
  ⟨(9,.identity,.delay 1 4),280⟩,
  ⟨(0,.atZero,.state 5),0⟩,
  ⟨(2,.atZero,.delay 1 5),0⟩,
  ⟨(5,.identity,.delay 1 5),210⟩,
  ⟨(5,.identity,.delay 2 5),210⟩,
  ⟨(9,.identity,.delay 1 5),280⟩,
  ⟨(4,.identity,.state 6),0⟩,
  ⟨(6,.identity,.state 6),0⟩,
  ⟨(9,.identity,.delay 1 6),280⟩,
  ⟨(3,.identity,.state 7),0⟩,
  ⟨(7,.identity,.state 7),0⟩,
  ⟨(9,.identity,.delay 1 7),280⟩,
  ⟨(8,.identity,.state 8),0⟩,
  ⟨(9,.identity,.delay 1 8),280⟩,
  ⟨(2,.atZero,.state 9),0⟩,
  ⟨(3,.identity,.reflected 9),210⟩,
  ⟨(3,.identity,.state 9),210⟩,
  ⟨(4,.identity,.reflected 9),210⟩,
  ⟨(4,.identity,.state 9),210⟩,
  ⟨(5,.identity,.reflected 9),210⟩,
  ⟨(5,.identity,.state 9),210⟩,
  ⟨(9,.identity,.state 9),280⟩]

def metadataAt (i : Fin fixtureCount) : GroupKey×ℕ :=
  metadata[i.val]'(by change i.val<36; exact i.isLt)

def keyOfTable (i : Fin fixtureCount) : GroupKey := (metadataAt i).1

def keyOfTerm (j : Fin 10) (t : SignedTerm) : GroupKey := (j,t.observation,t.argument)

def catalogueKeys : List GroupKey := (List.finRange fixtureCount).map keyOfTable

def formalKeys : List GroupKey :=
  (List.finRange 10).flatMap (fun j =>
    ((rowTerms j).filter fun t => decide (t.argument≠.frequency)).map (keyOfTerm j))

theorem catalogue_cover : ∀ k ∈ formalKeys, k ∈ catalogueKeys := by native_decide

theorem catalogue_unique : Function.Injective keyOfTable := by
  change ∀ i j : Fin fixtureCount, keyOfTable i=keyOfTable j → i=j
  native_decide

theorem metadata_average (i : Fin fixtureCount)
    (h : (metadataAt i).1.2.1=.average) : (metadataAt i).2=0 := by
  revert i
  native_decide

theorem metadata_active (i : Fin fixtureCount) : (metadataAt i).1.2.2 ≠ .frequency := by
  revert i
  native_decide

theorem metadata_atZero (i : Fin fixtureCount)
    (h : (metadataAt i).1.2.1=.atZero) : (metadataAt i).2=0 := by
  revert i
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
