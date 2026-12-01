import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnSums

/-! Assemble the actual grouped raw derivative along an input row. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def tableAction (j : Fin 10) (f : Family) (g : MultiplierTable) : Ambient :=
  if inputRow g.factor=some j then
    injectL g.target (multiplierAction g.observation g.factor (injectL j f) (groupValue g))
  else 0

def catalogueAction (j : Fin 10) (f : Family) (q : Fin groupCount) : Ambient :=
  tableAction j f (catalogue q)

theorem grouped_derivative_ambient (j : Fin 10) (f : Family) :
    gatherRows (fun i => lowerWordsDerivative roundedDelta regeneratedAmbient i) (injectL j f) =
      ∑ q : Fin groupCount, catalogueAction j f q := by
  ext i
  let P : Ambient →L[ℂ] Family := rowProject i
  change (gatherRows (fun k => lowerWordsDerivative roundedDelta regeneratedAmbient k) (injectL j f)) i =
    P (∑ q, catalogueAction j f q)
  rw [gatherRows_apply,grouped_derivative_eq,groupedRowValue,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  let g := catalogue q
  change (if g.target=i then
    multiplierAction g.observation g.factor (injectL j f) (groupModel i g.observation g.factor).value
    else 0) = P (catalogueAction j f q)
  by_cases hg : g.target=i
  · rw [ite_eq_left hg]
    have hModel : (groupModel i g.observation g.factor).value=groupValue g := by
      change (groupModel i g.observation g.factor).value=(groupModel g.target g.observation g.factor).value
      rw [hg]
    rw [hModel]
    by_cases h : inputRow g.factor=some j
    · change _=P (if inputRow g.factor=some j then
        injectL g.target (multiplierAction g.observation g.factor (injectL j f) (groupValue g)) else 0)
      rw [ite_eq_left h]
      change _=rowProject i (injectL g.target _)
      rw [project_inject,ite_eq_left hg.symm]
    · change _=P (if inputRow g.factor=some j then
        injectL g.target (multiplierAction g.observation g.factor (injectL j f) (groupValue g)) else 0)
      rw [ite_eq_right h,map_zero]
      exact zero_multiplierAction _ _ _ _ (factor_other h f)
  · rw [ite_eq_right hg]
    change 0=P (if inputRow g.factor=some j then
      injectL g.target (multiplierAction g.observation g.factor (injectL j f) (groupValue g)) else 0)
    split_ifs
    · change 0=rowProject i (injectL g.target _)
      rw [project_inject,ite_eq_right (Ne.symm hg)]
    · rw [map_zero]

theorem catalogueTimeBand : ∀ i : Fin groupCount, (catalogue i).k ≤ 350 := by native_decide

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
