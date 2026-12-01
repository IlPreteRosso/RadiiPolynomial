import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.EquationSymmetry
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.NormalizedResidual

/-! A strict derivative defect forces the actual normalized preconditioner
onto the complete cosine state. Its spatial head must then be invertible
over the parameter algebra to detect zeros. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def zeroModeSymbol (n : Grid) : ℂ := if n.1=0 then 1 else 0

private def zeroModeCut : Family →L[ℂ] Family :=
  diagCLM zeroModeSymbol 1 (fun n => by unfold zeroModeSymbol; split_ifs <;> simp)

private theorem zeroModeCut_cosine {x : Family} (h : CosineFamily x) :
    CosineFamily (zeroModeCut x) := by
  apply diag_cosine
  · intro n; simp [zeroModeSymbol,neg_eq_zero]
  · intro n; rfl
  · intro n; rfl
  · intro n; unfold zeroModeSymbol; split_ifs <;> simp
  · exact h

theorem normalizedPreconditioner_cosine {x : Family} (hx : CosineFamily x) :
    CosineFamily (normalizedPreconditioner x) := by
  change CosineFamily (preconditionedLinear x + regeneratedInverse (zeroModeCut x))
  exact (preconditionedLinear_cosine hx).add (regeneratedInverse_cosine (zeroModeCut_cosine hx))

def normalizedDG (u : Family) : Family →L[ℂ] Family :=
  familyDropConstant +
    familyLapRescale.comp (mulLeftCLM (chartBeta*(1-3*u^2)))

set_option maxRecDepth 2048 in
theorem hasFDerivAt_normalized (u : Family) :
    HasFDerivAt chartResidual (normalizedDG u) u := by
  have h := ((hasFDerivAt_id u).sub (hasFDerivAt_pow (𝕜 := ℂ) 3 (x := u))).sub_const chartC
  have hm := (mulLeftCLM chartBeta).hasFDerivAt.comp u h
  have hp := familyLapRescale.hasFDerivAt.comp u hm
  convert familyDropConstant.hasFDerivAt.add hp using 1
  · rfl
  · ext x
    simp [normalizedDG,nsmul_eq_mul]
    rw [← map_sub]
    congr 1
    ring

theorem normalizedDG_cosine {x v : Family} (hx : CosineFamily x) (hv : CosineFamily v) :
    CosineFamily (normalizedDG x v) := by
  have h3 : CosineFamily (3:Family) := by
    apply (cosine_iff_fixed _).mpr
    simp only [map_ofNat,eq_self,and_self]
  have hB := chartBeta_cosine.mul (CosineFamily.one.sub (h3.mul (hx.pow 2)))
  exact (dropConstant_cosine hv).add (inverseLap_cosine (hB.mul hv))

theorem derivative_factor (u : Family) :
    preconditionedDG u = normalizedPreconditioner.comp (normalizedDG u) := by
  have h := normalizedPreconditioner.hasFDerivAt.comp u (hasFDerivAt_normalized u)
  have he : preconditionedG = normalizedPreconditioner ∘ chartResidual :=
    funext preconditionedG_factor
  rw [← he] at h
  exact (hasFDerivAt_preconditionedG u).unique h

theorem actualCosineDG
    (u v : CosineCoefficients) : preconditionedDG (u : Family) (v : Family) ∈ cosineSubspace :=
  cosine_mem (preconditionedDG_cosine (cosine_state u) (cosine_state v))

def cosineNormalizedPreconditioner : CosineCoefficients →L[ℝ] CosineCoefficients :=
  (((normalizedPreconditioner.restrictScalars ℝ).comp cosineSubspace.subtypeL).codRestrict
    cosineSubspace (fun v => cosine_mem (normalizedPreconditioner_cosine (cosine_state v))))

def cosineNormalizedDG (u : CosineCoefficients) : CosineCoefficients →L[ℝ] CosineCoefficients :=
  (((normalizedDG (u : Family)).restrictScalars ℝ).comp cosineSubspace.subtypeL).codRestrict
    cosineSubspace (fun v => cosine_mem (normalizedDG_cosine (cosine_state u) (cosine_state v)))

set_option maxRecDepth 2048 in
theorem cosineDerivative_factor (u : CosineCoefficients) :
    restrictDG actualCosineDG u = cosineNormalizedPreconditioner.comp (cosineNormalizedDG u) := by
  ext v
  change (preconditionedDG (u : Family)) (v : Family) =
    normalizedPreconditioner ((normalizedDG (u : Family)) (v : Family))
  rw [derivative_factor,ContinuousLinearMap.comp_apply]

theorem normalized_surjective_of_defect
    (hZ : ‖ContinuousLinearMap.id ℝ CosineCoefficients -
      restrictDG actualCosineDG cosineCenter‖ ≤ derivativeDefectBound) :
    Function.Surjective cosineNormalizedPreconditioner := by
  rw [cosineDerivative_factor] at hZ
  have ht : ‖ContinuousLinearMap.id ℝ CosineCoefficients -
      cosineNormalizedPreconditioner.comp (cosineNormalizedDG cosineCenter)‖ < 1 :=
    hZ.trans_lt (by norm_num [derivativeDefectBound])
  obtain ⟨V,hV,_⟩ := RadiiPolynomial.invertible_comp_form ht
  intro x
  refine ⟨cosineNormalizedDG cosineCenter (V x),?_⟩
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
    congrArg (fun f : CosineCoefficients →L[ℝ] CosineCoefficients => f x) hV

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
