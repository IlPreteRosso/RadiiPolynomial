import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawReality

/-! The conjugate coefficient reflection becomes scalar conjugation
under Fourier realization. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped ComplexConjugate

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem scalarRealization_conj (θ t : ℝ) (f : Family) :
    scalarRealization θ t (familyConj f)=starRingEnd ℂ (scalarRealization θ t f) := by
  let E := scalarRealization θ t
  let ρ : Family →A[ℂ] Family := lpOneAlg.refl familyReflWeight
  let κ : Family ≃ₗᵢ⋆[ℂ] Family := coeffConj
  let L : Family→ₗ[ℂ]ℂ :=
    { toFun := fun f => starRingEnd ℂ (E (κ f))
      map_add' f g := by simp only [map_add]
      map_smul' c f := by
        rw [map_smulₛₗ,map_smul]
        change starRingEnd ℂ ((starRingEnd ℂ c)*E (κ f)) =
          c*starRingEnd ℂ (E (κ f))
        rw [map_mul]
        simp only [starRingEnd_apply,star_star] }
  let Lc : Family→L[ℂ]ℂ := L.mkContinuous 1 (by
    intro f
    change ‖starRingEnd ℂ (E (κ f))‖≤1*‖f‖
    rw [Complex.norm_conj,one_mul]
    exact (norm_scalarRealization_le θ t (κ f)).trans_eq (κ.norm_map f))
  have h : Lc=E.toContinuousLinearMap.comp ρ.toContinuousLinearMap := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change starRingEnd ℂ (scalarRealization θ t (coeffConj (single (k,n) 1:Family))) =
      scalarRealization θ t (refl familyReflWeight (single (k,n) 1))
    rw [coeffConj_single_one,refl_single,scalarRealization_atom]
    change starRingEnd ℂ (phase θ n*phase t k)=scalarRealization θ t (single (-k,-n) 1)
    rw [scalarRealization_atom,map_mul,
      ←phase_conj_neg θ (-n),←phase_conj_neg t (-k),neg_neg,neg_neg]
  have h' := DFunLike.congr_fun h (ρ f)
  change starRingEnd ℂ (E (κ (ρ f)))=E (ρ (ρ f)) at h'
  rw [show ρ (ρ f)=f from refl_refl _ f] at h'
  have h'' := congrArg (starRingEnd ℂ) h'
  simpa only [E,κ,ρ,familyConj,starRingEnd_apply,star_star] using h''

theorem scalarRealization_im_zero (θ t : ℝ) (f : Family) (hf : familyConj f=f) :
    (scalarRealization θ t f).im=0 := by
  have h := scalarRealization_conj θ t f
  rw [hf] at h
  have hi := congrArg Complex.im h
  simp only [starRingEnd_apply] at hi
  exact CharZero.eq_neg_self_iff.mp hi

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
