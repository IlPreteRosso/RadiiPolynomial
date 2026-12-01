import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnNumerator
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadWitnessReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound

/-! The signed reconstruction has no omitted parameter modes.
Restricting to a shard keeps exactly the multiplier groups that its
declared input lanes use. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem bucketWindow (s count c : ℕ) (hc : c<count) (j i : Fin 10)
    (hj : (nearLayout[s+c]!).1=j) :
    (bucketGroups (groupsInWindow s count))[j.val*10+i.val]! =
      (bucketGroups groupCatalogue.toList)[j.val*10+i.val]! := by
  rw [bucketGroups_at,bucketGroups_at]
  rw [groupsInWindow_eq]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro g _
  rcases hm : inputRow g.factor with _ | l
  · simp
  · by_cases he : l=j
    · subst l
      have hmem : j∈(List.range count).map (fun q => (nearLayout[s+q]!).1) :=
        List.mem_map.mpr ⟨c,List.mem_range.mpr hc,hj⟩
      simp [hmem]
    · simp [he]

theorem computedHeadEntry_window (s count c : ℕ) (hc : c<count) (i n : ℕ) :
    computedHeadEntry (bucketGroups (groupsInWindow s count)) (s+c) i n =
      computedHeadEntry (bucketGroups groupCatalogue.toList) (s+c) i n := by
  unfold computedHeadEntry derivativeNumerator
  rcases hb : nearLayout[s+c]! with ⟨j,k⟩
  rcases ht : layout[i]! with ⟨r,l⟩
  dsimp only
  rw [bucketWindow s count c hc j r (congrArg Prod.fst hb)]

theorem catalogueParameterBand :
    ∀ i : Fin groupCount, (catalogue i).n ≤ 100 := by
  intro i
  fin_cases i <;> decide

private theorem in_catalogue_hasBand (g : MultiplierTable) (h : g∈groupCatalogue.toList) : g.n ≤ 100 := by
  rw [groupCatalogue,Array.toList_ofFn,List.ofFn_eq_map] at h
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  rw [←hi]
  exact catalogueParameterBand i

private theorem lookup_parameter_zero (g : MultiplierTable) (data : Array (ℤ×ℤ))
    (p : ℤ×ℤ) (hg : g.n ≤ 100) (h : 100<p.2.natAbs) :
    lookupCoefficient g data p=(0,0) := by
  unfold lookupCoefficient
  have ho : ¬indexed g.k g.n p := by
    intro he
    have h' := ((indexed_iff_abs _ _ _).mp he).2
    omega
  rw [ite_eq_right ho]

theorem contribution_parameter_zero (g : MultiplierTable) (data : Array (ℤ×ℤ))
    (hg : g.n ≤ 100) (k l n : ℤ) (h : 100<n.natAbs) (a : ℤ×ℤ) :
    groupContribution g data k l n a=(0,0) := by
  have hlookup (m : ℤ) : lookupCoefficient g data (m,n)=(0,0) :=
    lookup_parameter_zero g data (m,n) hg h
  have hs (m : ℤ) : selectedCoeff g data m l n=(0,0) := by
    unfold selectedCoeff
    cases he : g.observation <;> simp [hlookup]
  unfold groupContribution
  generalize (match g.factor with | .delay s _ => phaseNumerator s k | _ => ((1,0),1)) = z
  rcases z with ⟨u,d⟩
  simp [hs,packedMul]

theorem numerator_parameter_zero (j i : Fin 10) (k l n : ℤ) (hn : 100<n.natAbs) :
    derivativeNumerator (bucketGroups groupCatalogue.toList) (j,k) (i,l) n=(0,0) := by
  have hn0 : n≠0 := by intro h; simp [h] at hn
  unfold derivativeNumerator
  dsimp only
  rw [bucketGroups_at]
  let entries := (groupCatalogue.toList.filter
      fun g => decide (inputRow g.factor=some j ∧ g.target=i)).map (fun g => (g,g.read))
  have hp (m : ℤ) (a : ℤ×ℤ) : principalContribution j i m l n a=(0,0) := by
    simp [principalContribution,hn0]
  have hcell (m : ℤ) (a : ℤ×ℤ) (init : ℤ×ℤ) :
      entries.foldl (fun z (g,data) => packedPlus z (groupContribution g data m l n a)) init = init := by
    have hEach (e : MultiplierTable×Array (ℤ×ℤ)) (he : e∈entries) :
        groupContribution e.1 e.2 m l n a=(0,0) := by
      unfold entries at he
      obtain ⟨g,hg,hh⟩ := List.mem_map.mp he
      rw [←hh]
      exact contribution_parameter_zero g _ (in_catalogue_hasBand g (List.mem_filter.mp hg).1)
        m l n hn a
    generalize he : entries=ls at *
    clear he
    induction ls generalizing init with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons]
      have he0 := hEach e (by simp)
      rcases e with ⟨g,v⟩
      dsimp only at he0 ⊢
      rw [he0,show packedPlus init (0,0)=init by rcases init; simp [packedPlus]]
      exact ih init (fun q hq => hEach q (List.mem_cons_of_mem _ hq))
  have hsum (atoms : List (ℤ×(ℤ×ℤ))) (init : ℤ×ℤ) :
      atoms.foldl (fun total (m,a) =>
        entries.foldl (fun z (g,data) => packedPlus z (groupContribution g data m l n a))
          (packedPlus total (principalContribution j i m l n a))) init = init := by
    induction atoms generalizing init with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨m,a⟩
      rw [List.foldl_cons,ih]
      dsimp only
      rw [hcell,hp]
      rcases init with ⟨x,y⟩
      simp [packedPlus]
  rw [hsum]
  split_ifs <;> rfl

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
