import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupIntegerAction
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundedStepDerivative

/-! The exact integer sum of the grouped multipliers agrees with the
actual approximate derivative on one ambient amplitude atom. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

def integerDecode (p : ℤ×ℤ) : ℂ := (derivativeDenom:ℂ)⁻¹*gaussianValue p

theorem integerDecode_add (a b : ℤ×ℤ) :
    integerDecode (packedPlus a b)=integerDecode a+integerDecode b := by
  simp only [integerDecode,gaussianValue_add,mul_add]

theorem integerDecode_zero : integerDecode (0,0)=0 := by simp [integerDecode,gaussianValue,gauss]

theorem fold_integerDecode {A : Type*} (l : List A) (f : A → ℤ×ℤ) (a : ℤ×ℤ) :
    integerDecode (l.foldl (fun z x => packedPlus z (f x)) a) =
      integerDecode a+(l.map fun u => integerDecode (f u)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,integerDecode_add,List.map_cons,List.sum_cons,add_assoc]

private def denominatorFactor (f : Factor) : ℕ :=
  match f with | .delay _ _ => 2*scaleNat | _ => 1

private theorem catalogue_den :
    ∀ i : Fin groupCount,
      denominatorFactor (catalogue i).factor*(catalogue i).den ∣ derivativeDenom := by native_decide

theorem factorNumerator_den (i : Fin groupCount) (k : ℤ) :
    (factorNumerator (catalogue i).factor k).2*(catalogue i).den∣derivativeDenom := by
  have hd := catalogue_den i
  have hs : (catalogue i).den∣derivativeDenom := (dvd_mul_left _ _).trans hd
  cases he : (catalogue i).factor with
  | delay s j =>
    simp only [factorNumerator,phaseNumerator]
    by_cases hm : s*k % 3=0
    · simp [hm,hs]
    · simp [denominatorFactor,he] at hd
      simpa [hm] using hd
  | state j => simpa [factorNumerator] using hs
  | reflected j => simpa [factorNumerator] using hs
  | frequency => simpa [factorNumerator] using hs

theorem factorNumerator_positive (f : Factor) (k : ℤ) : 0<(factorNumerator f k).2 := by
  cases f with
  | delay s j =>
    change 0 < (phaseNumerator s k).2
    unfold phaseNumerator
    by_cases hm : s*k % 3=0 <;> simp [hm,scaleNat]
  | state _ => change 0<(1:ℕ); omega
  | reflected _ => change 0<(1:ℕ); omega
  | frequency => change 0<(1:ℕ); omega

theorem factor_other {f : Factor} {j : Fin 10} (hf : inputRow f≠some j)
    (g : Family) : factorLinear roundedDelta f (injectL j g)=0 := by
  cases f with
  | frequency => simp [factorLinear]
  | state q =>
    have h : q≠j := fun e => hf (by simp [inputRow,e])
    simp only [factorLinear,project_inject,h,ite_false]
  | delay s q =>
    have h : q≠j := fun e => hf (by simp [inputRow,e])
    change roundedDelta s (rowProject q (injectL j g))=0
    rw [project_inject,ite_eq_right h,map_zero]
  | reflected q =>
    have h : q≠j := fun e => hf (by simp [inputRow,e])
    change timeReflect (rowProject q (injectL j g))=0
    rw [project_inject,ite_eq_right h,map_zero]

theorem zero_multiplierAction (s : Observation) (f : Factor) (v : Ambient) (m : Family)
    (h : factorLinear roundedDelta f v=0) : multiplierAction s f v m=0 := by
  cases s <;> simp [multiplierAction,h]

private theorem sum_filter_map {A R : Type*} [AddMonoid R] (l : List A) (p : A→Bool) (f : A→R) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h:p a <;> simp [h,ih]

theorem catalogue_sum (j i : Fin 10) (f : MultiplierTable→ℂ) :
    ((groupCatalogue.toList.filter fun g => decide (inputRow g.factor=some j∧g.target=i)).map f).sum =
      ∑ q : Fin groupCount,
        if inputRow (catalogue q).factor=some j∧(catalogue q).target=i then f (catalogue q) else 0 := by
  rw [sum_filter_map,groupCatalogue,Array.toList_ofFn,List.map_ofFn,List.ofFn_eq_map,
    ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [Function.comp_apply,decide_eq_true_eq]

theorem scalar_grouped_column (j i : Fin 10) (k l n : ℤ) (a : ℤ×ℤ) :
    let groups := bucketGroups groupCatalogue.toList
    let cells := groups[j.val*10+i.val]!
    toRealSeq (lowerWordsDerivative roundedDelta regeneratedAmbient i
      (injectL j (single (k,0) (gaussianValue a)))) (l,n) =
      integerDecode (cells.foldl (init:=(0,0)) fun sum (g,data) =>
          packedPlus sum (groupContribution g data k l n a)) := by
  simp only [grouped_derivative_eq]
  rw [bucketGroups_at,fold_integerDecode,integerDecode_zero,zero_add,List.map_map,catalogue_sum]
  unfold groupedRowValue
  rw [toRealSeq_finset_sum]
  apply Finset.sum_congr rfl
  intro q _
  let g := catalogue q
  change toRealSeq (if g.target=i then multiplierAction g.observation g.factor
      (injectL j (single (k,0) (gaussianValue a)))
      (groupModel i g.observation g.factor).value else 0) (l,n) =
      if inputRow g.factor=some j ∧ g.target=i then
        integerDecode (groupContribution g g.read k l n a) else 0
  by_cases h : g.target=i
  · rw [ite_eq_left h]
    by_cases hj : inputRow g.factor=some j
    · rw [ite_eq_left ⟨hj,h⟩]
      have hact := groupAction_column g (catalogue_geometry q)
        (catalogue_atZero q) (catalogue_average q) hj k l n (gaussianValue a)
      have hQ : (groupModel i g.observation g.factor).value=groupValue g := by
        change (groupModel i g.observation g.factor).value=(groupModel g.target g.observation g.factor).value
        rw [h]
      rw [hQ,hact]
      exact (contribution_value g g.read k l n a (factorNumerator_den q k)
        (factorNumerator_positive g.factor k) (catalogue_geometry q).2.2.2.2.1).symm
    · rw [ite_eq_right (fun h' => hj h'.1)]
      have hz := factor_other hj (single (k,0) (gaussianValue a))
      rw [zero_multiplierAction _ _ _ _ hz]
      exact congrFun toRealSeq_zero _
  · rw [ite_eq_right h,ite_eq_right (fun h' => h h'.2)]
    exact congrFun toRealSeq_zero _

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
