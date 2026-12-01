import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FrozenTrace

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NormMeasures

/-! The decoded reference is the actual frozen phase polynomial used
in the matching equations, including the separate zero mode. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting Finset
open scoped ComplexConjugate

def refMode (k : Fin 601) : ℤ := (k.val:ℤ)-300

def referenceRats (o : Label) (i : Fin 3) (k : ℤ) : ℚ×ℚ :=
  if h : k.natAbs<71 then
    let p : Mode := ⟨k.natAbs,h⟩
    (realAmplitude (boundary o) p i,
      if k=0 then 0 else if k<0 then -imagAmplitude (boundary o) p i else imagAmplitude (boundary o) p i)
  else (0,0)

def importedReference (o : Label) (j : Fin 3) (k : Fin 601) : GI :=
  (refData o)[key j.val k.val]!

theorem reference_packets_exact (o : Label) :
    ∀ (j : Fin 3) (k : Fin 601),
      ((importedReference o j k).re:ℚ)/(scale:ℚ) = (referenceRats o j (refMode k)).1 ∧
      ((importedReference o j k).im:ℚ)/(scale:ℚ) = (referenceRats o j (refMode k)).2 := by
  cases o <;> native_decide

private theorem reference_mode_value (o : Label) (j : Fin 3) (k : ℤ) :
    referenceCoeff (boundary o) j k =
      (((referenceRats o j k).1:ℚ):ℂ)+Complex.I*(((referenceRats o j k).2:ℚ):ℂ) := by
  by_cases h : k.natAbs<71
  · let p : Mode := ⟨k.natAbs,h⟩
    unfold referenceCoeff referenceLayer
    rw [toRealSeq_finset_sum]
    have hrow (q : Mode) (hq : q≠p) :
        toRealSeq (referenceTerm (boundary o) j q) k=0 := by
      have h₀ : q.val≠k.natAbs := by
        intro h'
        exact hq (Fin.ext h')
      unfold referenceTerm
      by_cases hz : q.val=0
      · have hk : k≠0 := by omega
        simp [hz,toRealSeq_single,hk]
      · have hkPos : k≠(q.val:ℤ) := by omega
        have hkNeg : k≠-(q.val:ℤ) := by omega
        simp [hz,toRealSeq_single,toRealSeq_add,Pi.add_apply,hkPos,hkNeg]
    rw [Finset.sum_eq_single p (fun q _ hq=> hrow q hq) (by simp)]
    by_cases hz : k=0
    · subst k
      simp [referenceTerm,referenceRats,p,toRealSeq_single]
    · have h0 : p.val≠0 := by dsimp [p];omega
      by_cases hs : k<0
      · have hk : k=-(p.val:ℤ) := by dsimp [p];omega
        have hk' : k≠(p.val:ℤ) := by omega
        simp only [referenceTerm,ite_eq_right h0,toRealSeq_add,Pi.add_apply,toRealSeq_single,
          ite_eq_right hk',ite_eq_left hk,zero_add,referenceRats,dite_eq_left h,ite_eq_right hz,ite_eq_left hs]
        simp [referenceAmplitude,p]
      · have hk : k=(p.val:ℤ) := by dsimp [p];omega
        have hk' : k≠-(p.val:ℤ) := by omega
        rw [referenceTerm,ite_eq_right h0,toRealSeq_add,Pi.add_apply]
        simp only [toRealSeq_single]
        rw [ite_eq_left hk,ite_eq_right hk',add_zero,referenceRats,dite_eq_left h]
        dsimp only
        rw [ite_eq_right hz,ite_eq_right hs]
        rfl
  · rw [frozen_ref_support _ _ _ (by omega)]
    simp [referenceRats,h]

theorem exact_frozen_coeff (o : Label) (j : Fin 3) (k : Fin 601) :
    referenceCoeff (boundary o) j (refMode k) =
      ((importedReference o j k:GI):ℂ)/(scale:ℂ) := by
  have h := reference_packets_exact o j k
  rw [reference_mode_value]
  have hR := congrArg (fun q : ℚ=>(q:ℝ)) h.1
  have hI := congrArg (fun q : ℚ=>(q:ℝ)) h.2
  push_cast at hR hI
  let z := importedReference o j k
  have hz : (⟨z.re,z.im⟩:GI)=z := by cases z; rfl
  have hRe : (z:ℂ).re=(z.re:ℝ) := by
    rw [←GaussianInt.re_toComplex z.re z.im,hz]
  have hIm : (z:ℂ).im=(z.im:ℝ) := by
    rw [←GaussianInt.im_toComplex z.re z.im,hz]
  apply Complex.ext
  · change _=((z:ℂ)/(scale:ℂ)).re
    have hR' : (z.re:ℝ)/(scale:ℝ)=(referenceRats o j (refMode k)).1 := hR
    rw [Complex.div_natCast_re,hRe,hR']
    simp [Complex.mul_re]
  · change _=((z:ℂ)/(scale:ℂ)).im
    have hI' : (z.im:ℝ)/(scale:ℝ)=(referenceRats o j (refMode k)).2 := hI
    rw [Complex.div_natCast_im,hIm,hI']
    simp [Complex.mul_im]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
