import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ExactHeadRead
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReflectionNumbers

/-! Connect the reflection checks on stored positive parameter
indices to the exact compressed head profile. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem numerator_window
    (s count c : ℕ) (hc : c<count) (p : Fin 10×ℤ) (n : ℤ) :
    derivativeNumerator (bucketGroups (groupsInWindow s count)) nearLayout[s+c]! p n =
    derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[s+c]! p n := by
  rcases hs : nearLayout[s+c]! with ⟨j,k⟩
  rcases p with ⟨r,l⟩
  unfold derivativeNumerator
  dsimp only
  rw [bucketWindow s count c hc j r (congrArg Prod.fst hs)]

theorem headNumerator_checked_reflection
    (s count : ℕ) (h : inputReflectionCheck (groupsInWindow s count) s count=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c) :
    HeadNumeratorReflection q := by
  intro i n hn hi
  have hb := inputReflection_at _ _ _ h hc i (show n.natAbs<101 by omega)
  rw [←hq] at hb
  have hslot : 3 ≤ (headRow i).1.val ∧ (headRow i).1.val ≤ 8 ∧ (headRow i).2≠0 := by
    simp only [doubleLane,mirrored,Bool.and_eq_true,decide_eq_true_eq] at hi
    exact ⟨hi.1.1,hi.1.2,hi.2⟩
  have hk := layoutInHead i
  rcases hi' : headRow i with ⟨j,k⟩
  rw [hi'] at hk hslot
  change checkInputTimeReflection (bucketGroups (groupsInWindow s count)) nearLayout[q.val]!
    (headRow i) n.natAbs=true at hb
  rw [hi',checkInputTimeReflection] at hb
  rw [ite_eq_left hslot] at hb
  have hRead := beq_iff_eq.mp hb
  rw [hq,numerator_window _ _ _ hc,numerator_window _ _ _ hc,←hq] at hRead
  have hk' : (-k).natAbs≤70 := by simpa only [Int.natAbs_neg] using hk
  rw [numerator_abs_parameter q j (-k) n hk',numerator_abs_parameter q j k n hk] at hRead
  simpa only [headNumerator,hi'] using hRead

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
