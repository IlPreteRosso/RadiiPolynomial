import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnSupportAndTable
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadPhase
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadDataReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParamEvenDerivative
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactEntryError

/-! The two reflected time coefficients represent one normalized head
entry. Retaining the Gaussian phase gives the exact signed readback. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def rawHeadColumn (q : Fin nearColumnCount) : Ambient :=
  let (j,k) := nearLayout[q.val]!
  roundedRawDerivative (columnDirection j k 0)

def headNumerator (q : Fin nearColumnCount) (i : Fin activeRows) (n : ℤ) : ℤ×ℤ :=
  derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[q.val]! (headRow i) n

theorem headNumerator_realization (q : Fin nearColumnCount) (i : Fin activeRows) (n : ℤ) :
    phaseInTable (headRow i).1 *
      toRealSeq (rawHeadColumn q (headRow i).1) ((headRow i).2,n) =
    integerDecode (headNumerator q i n) := by
  rcases h : nearLayout[q.val]! with ⟨j,k⟩
  rcases h' : headRow i with ⟨l,m⟩
  have hk := layoutInHead i
  rw [h'] at hk
  simpa only [rawHeadColumn,headNumerator,h,h',phaseInTable] using
    numericalColumn_agrees j l k m n hk

theorem entry_reflection_decode (j : Fin 10) (z : ℤ×ℤ) :
    integerDecode (reflectedEntry j z)=reflectionSign j*integerDecode z := by
  rcases z with ⟨a,b⟩
  by_cases hs : j=4∨j=6∨j=8
  · simp [reflectedEntry,pairNegate,isSine,hs,reflectionSign,integerDecode,gaussianValue,gauss]
    ring
  · simp [reflectedEntry,isSine,hs,reflectionSign]

def HeadNumeratorReflection (q : Fin nearColumnCount) : Prop :=
  ∀ (i : Fin activeRows) (n : ℤ), n.natAbs ≤ 100 →
    doubleLane (headRow i).1 (headRow i).2=true →
    derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[q.val]!
      ((headRow i).1,-(headRow i).2) n =
      reflectedEntry (headRow i).1 (headNumerator q i n)

/-- The head-row numerator is unchanged by replacing the parameter index with its absolute value. -/
theorem numerator_abs_parameter (q : Fin nearColumnCount) (j : Fin 10) (k n : ℤ)
    (hk : k.natAbs ≤ 70) :
    derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[q.val]! (j,k) (n.natAbs:ℤ) =
      derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[q.val]! (j,k) n := by
  by_cases h : 0 ≤ n
  · rw [show (n.natAbs:ℤ)=n by omega]
  · rcases hq : nearLayout[q.val]! with ⟨a,b⟩
    have he := numerator_even_parameter a j b k (n.natAbs:ℤ) hk
    rw [show -(n.natAbs:ℤ)=n by omega] at he
    exact he.symm

theorem headColumn_compact_profile (q : Fin nearColumnCount) (href : HeadNumeratorReflection q)
    (i : Fin activeRows) :
    compress (rawHeadColumn q) i =
      (realHeadWeight i:ℂ) • paramSynth 100 (fun n => integerDecode (headNumerator q i n)) := by
  apply ext_toRealSeq
  funext n
  rw [compress_projection,extractLane_coeff,toRealSeq_smul,Pi.smul_apply,paramSynth_coeff]
  rcases h : headRow i with ⟨l,k⟩
  have hk := layoutInHead i
  rw [h] at hk
  have hϕ : analysisPhase l k=phaseInTable l := by simpa [h] using phaseInTable_analysis i
  have hfwd : phaseInTable l * toRealSeq (rawHeadColumn q l) (k,n) =
      integerDecode (headNumerator q i n) := by simpa [h] using headNumerator_realization q i n
  have hback :
      phaseInTable l * toRealSeq (rawHeadColumn q l) (-k,n) =
      integerDecode (derivativeNumerator (bucketGroups groupCatalogue.toList) nearLayout[q.val]!
        (l,-k) n) := by
    rcases hq : nearLayout[q.val]! with ⟨j,m⟩
    have hm : (-k).natAbs ≤ 70 := by simpa only [Int.natAbs_neg] using hk
    simpa only [rawHeadColumn,hq,phaseInTable] using numericalColumn_agrees j l m (-k) n hm
  have hw : timeWeight (-k)=timeWeight k := by simp [timeWeight]
  have hW : realHeadWeight i=(if doubleLane l k then 2 else 1)*timeWeight k := by
    simp [realHeadWeight,h]
  dsimp only
  rw [hϕ,hw,hW]
  change ((timeWeight k:ℝ):ℂ)*phaseInTable l*toRealSeq (rawHeadColumn q l) (k,n) +
    (if doubleLane l k then ((timeWeight k:ℝ):ℂ)*analysisPhase l (-k)*
        toRealSeq (rawHeadColumn q l) (-k,n) else 0) =
      (((if doubleLane l k then 2 else 1)*timeWeight k:ℝ):ℂ) *
        (if n.natAbs ≤ 100 then integerDecode (headNumerator q i n) else 0)
  rw [mul_assoc,hfwd]
  by_cases hb : doubleLane l k=true
  · have hneg : analysisPhase l (-k)=reflectionSign l*phaseInTable l := by
      simpa only [h] using phaseInTable_reflected i
    rw [ite_eq_left hb,hneg,show ∀ a b c d : ℂ, a*(b*c)*d=a*b*(c*d) by
      intros; ring,hback]
    by_cases hn : n.natAbs ≤ 100
    · rw [ite_eq_left hn,show derivativeNumerator (bucketGroups groupCatalogue.toList)
        nearLayout[q.val]! (l,-k) n=reflectedEntry l (headNumerator q i n) from by
          simpa only [h] using href i n hn (by simpa [h] using hb)]
      rw [entry_reflection_decode]
      have hs : reflectionSign l*reflectionSign l=1 := by
        unfold reflectionSign
        split_ifs <;> norm_num
      simp only [hb,ite_true,Complex.ofReal_mul,Complex.ofReal_ofNat]
      rw [show ∀ a b c : ℂ, (a*b)*(b*c)=(a*c)*(b*b) by intros; ring,hs,mul_one]
      ring
    · rcases hq : nearLayout[q.val]! with ⟨j,m⟩
      have he := numerator_parameter_zero j l m k n (not_le.mp hn)
      have he' := numerator_parameter_zero j l m (-k) n (not_le.mp hn)
      simp [headNumerator,hq,h,he,he',integerDecode_zero,hn]
  · simp only [hb,Bool.false_eq_true,ite_false,one_mul,add_zero]
    by_cases hn : n.natAbs ≤ 100
    · rw [ite_eq_left hn]
    · rcases hq : nearLayout[q.val]! with ⟨j,m⟩
      have he := numerator_parameter_zero j l m k n (not_le.mp hn)
      simp [headNumerator,hq,h,he,integerDecode_zero,hn]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
