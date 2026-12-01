import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnSums
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnAtoms
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReturnSplit

/-! The signed integer numerator computed from the grouped tables is
the indicated coefficient of the actual round-phase derivative. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

theorem truncation_by_source (i : Fin 10) (v : Ambient) :
    truncationCLM i v = if 3 ≤ i.val then finiteDeriv (rowProject (tailSwap i) v) else 0 := by
  fin_cases i <;> rfl

theorem principalTarget_iff :
    ∀ j i : Fin 10, principalTarget j=some i ↔ 3 ≤ i.val ∧ tailSwap i=j := by native_decide

theorem principal_coefficient (j i : Fin 10) (k l n : ℤ) (a : ℤ×ℤ)
    (hl : l.natAbs ≤ 70) :
    toRealSeq (truncationCLM i (injectL j (single (k,0) (gaussianValue a)))) (l,n) =
      integerDecode (principalContribution j i k l n a) := by
  rw [truncation_by_source,principalContribution,project_inject]
  simp only [principalTarget_iff]
  by_cases hi : 3 ≤ i.val
  · by_cases hj : tailSwap i=j
    · rw [ite_eq_left hi,ite_eq_left hj]
      have hh : (l,n)=(k,0) ↔ l=k ∧ n=0 := by simp
      rw [finiteDeriv,diagCLM_single,toRealSeq_single]
      by_cases hp : l=k ∧ n=0
      · rw [ite_eq_left (hh.mpr hp),ite_eq_left ⟨⟨hi,hj⟩,hp⟩]
        have hk : k.natAbs ≤ 70 := hp.1 ▸ hl
        rw [derivSymbol,ite_eq_left hk,integerDecode,gaussianValue_mul]
        have hN : (derivativeDenom:ℂ)≠0 := by norm_num [derivativeDenom,scaleNat]
        change (I*(k:ℂ))*gaussianValue a =
          (derivativeDenom:ℂ)⁻¹*(gauss 0 (k*(derivativeDenom:ℤ))*gaussianValue a)
        simp only [gauss,Int.cast_zero,zero_add,Int.cast_mul,Int.cast_natCast]
        field_simp
      · rw [ite_eq_right (fun h => hp (hh.mp h)),ite_eq_right (fun h => hp h.2),integerDecode_zero]
    · simp [hi,hj,integerDecode_zero,toRealSeq_zero]
  · simp [hi,integerDecode_zero,toRealSeq_zero]

theorem integerDecode_sine (a : ℤ×ℤ) : integerDecode (packedMul (0,1) a)=I*integerDecode a := by
  rw [integerDecode,gaussianValue_mul]
  have h : gaussianValue (0,1)=I := by simp [gaussianValue,gauss]
  rw [h]
  unfold integerDecode
  ring

def groupedFoldRow (g : List (MultiplierTable × Array (ℤ×ℤ))) (j i : Fin 10)
    (l n : ℤ) (z : ℤ×(ℤ×ℤ)) : ℤ×ℤ :=
  g.foldl (fun sum (t,data) => packedPlus sum (groupContribution t data z.1 l n z.2))
    (principalContribution j i z.1 l n z.2)

theorem integerDecode_foldRows
    (g : List (MultiplierTable × Array (ℤ×ℤ))) (j i : Fin 10) (l n : ℤ)
    (atoms : List (ℤ×(ℤ×ℤ))) (init : ℤ×ℤ) :
    integerDecode
      (atoms.foldl (fun total (m,a) =>
        g.foldl (fun z (t,data) => packedPlus z (groupContribution t data m l n a))
          (packedPlus total (principalContribution j i m l n a))) init) =
      integerDecode init+(atoms.map (fun z => integerDecode (groupedFoldRow g j i l n z))).sum := by
  induction atoms generalizing init with
  | nil => simp
  | cons z atoms ih =>
    rcases z with ⟨m,a⟩
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    rw [groupedFoldRow,fold_integerDecode,fold_integerDecode,integerDecode_add]
    abel

private theorem roundedRaw_column_atom (j i : Fin 10) (k l n : ℤ) (a : ℤ×ℤ)
    (hl : l.natAbs ≤ 70) :
    toRealSeq (roundedRawDerivative (injectL j (single (k,0) (gaussianValue a))) i) (l,n) =
      integerDecode
        (groupedFoldRow ((bucketGroups groupCatalogue.toList)[j.val*10+i.val]!) j i l n (k,a)) := by
  rw [roundedRawDerivative,gatherRows_apply,add_apply,toRealSeq_add,Pi.add_apply,
    principal_coefficient _ _ _ _ _ _ hl,scalar_grouped_column]
  unfold groupedFoldRow
  rw [fold_integerDecode,fold_integerDecode,integerDecode_zero,zero_add]

theorem numericalColumn_agrees (j i : Fin 10) (k l n : ℤ)
    (hl : l.natAbs ≤ 70) :
    (if isSine i then I else 1)*
      toRealSeq (roundedRawDerivative (columnDirection j k 0) i) (l,n) =
      integerDecode (derivativeNumerator (bucketGroups groupCatalogue.toList) (j,k) (i,l) n) := by
  let L : Ambient →L[ℂ] ℂ := (coeffCLM (l,n)).comp ((rowProject i).comp roundedRawDerivative)
  have hsum : L (columnDirection j k 0) =
      ((directionAtoms j k).map (fun z =>
        L (injectL j (single (z.1,0) (gaussianValue z.2))))).sum := by
    unfold columnDirection timeDirection
    change (L.comp (injectL j)) (((directionAtoms j k).map
      (fun (m,a) => single (m,0) (gaussianValue a))).sum)=_
    rw [map_list_sum,List.map_map]
    congr 1
  change (if isSine i then I else 1)*L (columnDirection j k 0) = _
  rw [hsum]
  have hn : ∀ z : ℤ×(ℤ×ℤ), L (injectL j (single (z.1,0) (gaussianValue z.2))) =
      integerDecode (groupedFoldRow ((bucketGroups groupCatalogue.toList)[j.val*10+i.val]!)
        j i l n z) :=
    fun z => roundedRaw_column_atom j i z.1 l n z.2 hl
  simp only [hn]
  unfold derivativeNumerator
  dsimp only
  split_ifs
  · rw [integerDecode_sine,integerDecode_foldRows,integerDecode_zero,zero_add]
  · rw [integerDecode_foldRows,integerDecode_zero,zero_add,one_mul]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
