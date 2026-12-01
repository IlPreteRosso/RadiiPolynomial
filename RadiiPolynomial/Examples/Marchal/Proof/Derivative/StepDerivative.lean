import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepCarrier
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.WordVariation

/-! The derivative and coarse curvature bound of the actual bounded
step with the literal phases and corrected tail. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def gatherRows (r : Fin 10 → RowOperator) : Ambient →L[ℂ] Ambient :=
  ∑ j, (injectL j).comp (r j)

theorem gatherRows_apply (r : Fin 10 → RowOperator) (x : Ambient) (j : Fin 10) :
    gatherRows r x j = r j x := by
  unfold gatherRows
  rw [sum_apply]
  let pr := PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j
  change pr (∑ i, (injectL i).comp (r i) x)=_
  rw [map_sum,Finset.sum_eq_single j]
  · simp [pr]
  · intro q _ hq
    simp [pr,Ne.symm hq]
  · simp

def truncationCLM (j : Fin 10) : RowOperator :=
  ![0,0,0,finiteDeriv.comp (rowProject 6),finiteDeriv.comp (rowProject 7),
    finiteDeriv.comp (rowProject 8),finiteDeriv.comp (rowProject 3),
    finiteDeriv.comp (rowProject 4),finiteDeriv.comp (rowProject 5),
    finiteDeriv.comp (rowProject 9)] j

theorem truncationCLM_apply (j : Fin 10) (x : Ambient) :
    truncationCLM j x=truncateDerivative x j := by
  fin_cases j <;> rfl

def rawDerivative (x : Ambient) : Ambient →L[ℂ] Ambient :=
  gatherRows (fun j => truncationCLM j+lowerWordsDerivative exactDelta x j)

def highCLM : Ambient →L[ℂ] Ambient :=
  gatherRows (fun j => if j.val<3 then 0 else highProject.comp (rowProject j))

theorem highCLM_apply (x : Ambient) : highCLM x=highInput x := by
  ext j
  rw [highCLM,gatherRows_apply]
  change (if j.val<3 then 0 else highProject.comp (rowProject j)) x =
    if j.val<3 then 0 else highProject (x j)
  split_ifs <;> rfl

theorem raw_hasFDerivAt (x : Ambient) : HasFDerivAt boundedRaw (rawDerivative x) x := by
  have h₁ (j : Fin 10) :
      HasFDerivAt (fun y => (injectL j) (truncateDerivative y j+lowerWords exactDelta y j))
        ((injectL j).comp (truncationCLM j+lowerWordsDerivative exactDelta x j)) x := by
    have t : HasFDerivAt (fun y => truncateDerivative y j) (truncationCLM j) x := by
      rw [← show (⇑(truncationCLM j) : Ambient→Family) = (fun y => truncateDerivative y j) from
        funext (truncationCLM_apply j)]
      exact (truncationCLM j).hasFDerivAt
    exact (injectL j).hasFDerivAt.comp x (t.add (lowerWords_hasFDerivAt exactDelta x j))
  have e : boundedRaw = (fun y => ∑ j, injectL j (truncateDerivative y j+lowerWords exactDelta y j)) := by
    funext y
    ext i
    let pr := PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) i
    change truncateDerivative y i+lowerWords exactDelta y i =
      pr (∑ j, injectL j (truncateDerivative y j+lowerWords exactDelta y j))
    rw [map_sum,Finset.sum_eq_single i]
    · simp [pr]
    · intro q _ hq; simp [pr,Ne.symm hq]
    · simp
  have ee : (fun y : Ambient => ∑ j, injectL j (truncateDerivative y j+lowerWords exactDelta y j)) =
      (∑ j : Fin 10, (fun y : Ambient => injectL j (truncateDerivative y j+lowerWords exactDelta y j))) := by
    funext y
    rw [Finset.sum_apply]
  rw [e,ee]
  unfold rawDerivative gatherRows
  exact HasFDerivAt.sum (u:=Finset.univ) (fun j _ => h₁ j)

def stepDerivative (x : Ambient) : Ambient →L[ℂ] Ambient :=
  highCLM + sourceReturn.comp (rawDerivative x)

theorem step_hasFDerivAt (x : Ambient) : HasFDerivAt stepAmbient (stepDerivative x) x := by
  have h : HasFDerivAt highInput highCLM x := by
    rw [← show (⇑highCLM : Ambient → Ambient)=highInput from funext highCLM_apply]
    exact highCLM.hasFDerivAt
  exact h.add (sourceReturn.hasFDerivAt.comp x (raw_hasFDerivAt x))

theorem norm_rawVariation (x y : Ambient)
    (hx : ‖x-regeneratedAmbient‖ ≤ 1/10^6) (hy : ‖y-regeneratedAmbient‖ ≤ 1/10^6) :
    ‖rawDerivative x-rawDerivative y‖ ≤ 3500*‖x-y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,sumNorm]
  have hpoint (i : Fin 10) :
      (rawDerivative x v-rawDerivative y v) i =
        lowerWordsDerivative exactDelta x i v-lowerWordsDerivative exactDelta y i v := by
    change rawDerivative x v i - rawDerivative y v i = _
    simp only [rawDerivative,gatherRows_apply,add_apply]
    abel
  simp only [hpoint]
  refine (Finset.sum_le_sum fun i _ => lowerVariation_apply x y v hx hy i).trans ?_
  simp only [←Finset.sum_mul,←Rat.cast_sum]
  have hb : (totalVariation:ℝ) ≤ 3500 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr totalVariation_check
    push_cast at h
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

theorem stepCurvature (x y : Ambient)
    (hx : ‖x-regeneratedAmbient‖ ≤ 1/10^6) (hy : ‖y-regeneratedAmbient‖ ≤ 1/10^6) :
    ‖stepDerivative x-stepDerivative y‖ ≤ 105000*‖x-y‖ := by
  have h : stepDerivative x-stepDerivative y =
      sourceReturn.comp (rawDerivative x-rawDerivative y) := by
    ext z
    simp [stepDerivative]
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul norm_sourceReturn_le (norm_rawVariation x y hx hy) (norm_nonneg _) (by norm_num)).trans_eq
      (by ring))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
