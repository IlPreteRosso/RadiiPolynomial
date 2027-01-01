import RadiiPolynomial.Core.Theorem
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Linear responses and relative errors

A returned equation has the form `M x = B f`, with data `f` and state `x`.
A Neumann bound on the state action gives the solution operator `G` and
controls its norm in terms of the actual forcing map `B`.

Conversely, when the responses `G f` are dense, relative accuracy of `B f`
determines the state action. Mathlib's `LinearMap.extendOfNorm` extends
the defect on these responses, even when several inputs produce the same
response. The strict bound makes the resulting action an automorphism.
-/

noncomputable section
namespace RadiiPolynomial.Response

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {q : ℝ}

/-- Solve on the state space and charge only the norm of the returned forcing.
The equivalence with the original, possibly unbounded, equation is a separate
obligation. No completeness of the forcing space is required. -/
theorem solve [CompleteSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {B : F →L[𝕜] X} {M : X →L[𝕜] X} {L : ℝ}
    (hb : ‖B‖ ≤ L) (hm : ‖ContinuousLinearMap.id 𝕜 X - M‖ ≤ q) (hq : q < 1) :
    M.IsInvertible ∧ ‖M.inverse.comp B‖ ≤ L / (1 - q) ∧
      ∀ x f, M x = B f ↔ x = M.inverse (B f) := by
  have hM : M.IsInvertible := by
    let u := Units.oneSub (ContinuousLinearMap.id 𝕜 X - M) (hm.trans_lt hq)
    refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
    change (1 : X →L[𝕜] X) - (1 - M) = M
    exact sub_sub_cancel _ _
  refine ⟨hM, ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg ((norm_nonneg _).trans hb) (sub_pos.mpr hq).le) fun f => ?_,
    fun x f => ⟨fun e => hM.injective (e.trans (hM.self_apply_inverse (B f)).symm),
      fun e => by rw [e, hM.self_apply_inverse]⟩⟩
  rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div]
  exact (norm_inverse_apply_le_of_norm_id_sub_comp_le
    (A := ContinuousLinearMap.id 𝕜 X) hM (by rwa [ContinuousLinearMap.id_comp]) hq (B f)).trans
      (div_le_div_of_nonneg_right (B.le_of_opNorm_le hb f) (sub_pos.mpr hq).le)

/-- For a known state action the relative test on a dense set of responses
has exactly the same admissible nonnegative bounds as the operator norm. -/
theorem relative_iff_norm_le {F : Type*} {G B : F → X} (hd : DenseRange G)
    {M : X →L[𝕜] X} (he : ∀ f, M (G f) = B f) (hq : 0 ≤ q) :
    (∀ f, ‖G f - B f‖ ≤ q * ‖G f‖) ↔ ‖ContinuousLinearMap.id 𝕜 X - M‖ ≤ q := by
  constructor
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hq fun x => ?_
    refine hd.induction (fun y ⟨f, hf⟩ => ?_)
      (isClosed_le (ContinuousLinearMap.id 𝕜 X - M).continuous.norm
        (continuous_const.mul continuous_norm)) x
    subst y
    change ‖G f - M (G f)‖ ≤ _
    rw [he]
    exact h f
  · intro h f
    rw [← he]
    exact (ContinuousLinearMap.id 𝕜 X - M).le_of_opNorm_le h (G f)

/-- A strict relative bound characterizes corrections obtained by applying
a unique near-identity automorphism to the response. The probe space may
be purely algebraic. In particular, no bounded inverse for `G` is assumed. -/
theorem relative_iff_existsUnique [CompleteSpace X] {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    (G B : F →ₗ[𝕜] X) (hd : DenseRange G) (hq : 0 ≤ q) (hq' : q < 1) :
    (∀ f, ‖G f - B f‖ ≤ q * ‖G f‖) ↔
      ∃! H : X ≃L[𝕜] X, ‖ContinuousLinearMap.id 𝕜 X - H.toContinuousLinearMap‖ ≤ q ∧
        ∀ f, H (G f) = B f := by
  constructor
  · intro h
    let K := (G - B).extendOfNorm G
    have hK : ‖K‖ ≤ q := LinearMap.opNorm_extendOfNorm_le hd hq h
    let H := ContinuousLinearEquiv.ofUnit (Units.oneSub K (hK.trans_lt hq'))
    have eq (f) : H (G f) = B f := by
      change G f - K (G f) = B f
      have hk : K (G f) = G f - B f := LinearMap.extendOfNorm_eq hd ⟨q, h⟩ f
      rw [hk, sub_sub_cancel]
    refine ⟨H, ⟨(relative_iff_norm_le hd (M := H.toContinuousLinearMap) eq hq).mp h, eq⟩,
      fun J hj => ?_⟩
    ext x
    exact hd.induction (fun y ⟨f, hf⟩ => hf ▸ (hj.2 f).trans (eq f).symm)
      (isClosed_eq J.continuous H.continuous) x
  · rintro ⟨H, ⟨hm, he⟩, _⟩
    exact (relative_iff_norm_le hd (M := H.toContinuousLinearMap) he hq).mpr hm

end RadiiPolynomial.Response
end
