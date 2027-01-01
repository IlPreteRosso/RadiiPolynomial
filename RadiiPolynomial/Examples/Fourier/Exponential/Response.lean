import RadiiPolynomial.Core.Response
import RadiiPolynomial.Examples.Fourier.Exponential.Analytic

/-!
# Response to a forcing at the validated exponential solution

Linearize the **symmetrized coefficient equation** at the selected zero.
Given a Fourier load `f`, solve `DFtil uTilde x = Λ f`. The load is smoothed
before applying the coefficient derivative inverse. The forcing need not be even.
This is a linear response statement, with no new nonlinear validation.
-/

noncomputable section

namespace FourierExponential

open RadiiPolynomial lpOneAlg Numbers Metric

local notation "Λ" => Family.Lam ν₆₅

local notation "Dₛ" => (DFtil uTilde)
local notation "Mₛ" => (Aop ∘L Dₛ)
local notation "Bₛ" => (Aop ∘L Λ)
local notation "qₛ" => ((Z0c : ℝ) + Z1c + Z2c * r0)

private theorem denseRange_Lam : DenseRange Λ := by
  intro x
  refine mem_closure_of_tendsto (hasSum_single x)
    (Filter.Eventually.of_forall fun s => ?_)
  refine ⟨∑ k ∈ s, (1 + (k : ℂ) ^ 2) • (single k (toRealSeq x k) : X), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Family.Lam_single, single_smul k (Family.lam k * toRealSeq x k),
    smul_smul, ← mul_assoc, mul_comm _ (Family.lam k), Family.lam_mul, one_mul,
    ← single_smul]

private theorem defect_uTilde :
    ‖ContinuousLinearMap.id ℂ X - Aop ∘L DFtil uTilde‖ ≤
      (Z0c : ℝ) + Z1c + Z2c * r0 := by
  have hu : uTilde ∈ closedBall ubar (r0 : ℝ) :=
    ball_subset_closedBall exponential_l1_solution.choose_spec.1
  exact norm_id_sub_comp_le_Z_bound Z0_bound Z1_bound (Z2_bound (by norm_num [r0]) r0_le_r1 hu)

private theorem strict_defect : qₛ < 1 := by norm_num [Z0c, Z1c, Z2c, r0]

/-- Invert the returned derivative on the actual smoothed forcing. -/
def linearResponse : X →L[ℂ] X := (Mₛ).inverse.comp Bₛ

private theorem returned_solve :
    (Mₛ).IsInvertible ∧ ‖linearResponse‖ ≤ (LC : ℝ) / (1 - qₛ) ∧
      ∀ x f, Mₛ x = Bₛ f ↔ x = linearResponse f :=
  Response.solve (B := Bₛ) (M := Mₛ)
    (ContinuousLinearMap.opNorm_le_bound _ (by exact_mod_cast LC_nonneg) norm_Aop_Lam_le)
    defect_uTilde strict_defect

/-- The original linearized coefficient equation, including uniqueness for each load. -/
theorem linearResponse_iff (x f : X) : Dₛ x = Λ f ↔ x = linearResponse f :=
  Aop_injective.eq_iff.symm.trans (returned_solve.2.2 x f)

/-- The gain accounts for smoothing before taking an operator norm. -/
theorem norm_linearResponse : ‖linearResponse‖ ≤ 34 :=
  returned_solve.2.1.trans (by norm_num [LC, Z0c, Z1c, Z2c, r0])

private theorem dense_comp {T B : X →L[ℂ] X}
    (ht : Function.Surjective T) (hb : DenseRange B) : DenseRange (T.comp B) := by
  rw [ContinuousLinearMap.coe_comp]
  exact ht.denseRange.comp hb T.continuous

private theorem denseRange_linearResponse : DenseRange linearResponse := by
  have hs : Function.Surjective ((Mₛ).inverse.comp Aop) :=
    fun x => ⟨Dₛ x, by
      rw [ContinuousLinearMap.comp_apply]
      exact returned_solve.1.inverse_apply_self x⟩
  rw [linearResponse, ← ContinuousLinearMap.comp_assoc]
  exact dense_comp hs denseRange_Lam

/-- The least relative bound for the approximate response is the full state
defect norm, despite testing only with smoothed loads. -/
theorem relative_iff_defect {q : ℝ} (hq : 0 ≤ q) :
    (∀ f, ‖linearResponse f - Bₛ f‖ ≤ q * ‖linearResponse f‖) ↔
      ‖ContinuousLinearMap.id ℂ X - Mₛ‖ ≤ q :=
  Response.relative_iff_norm_le denseRange_linearResponse (M := Mₛ)
    (fun f => (returned_solve.2.2 _ f).mpr rfl) hq

/-- The existing enclosure supplies a relative error of at most 2.6 percent. -/
theorem relative_error (f : X) :
    ‖linearResponse f - Bₛ f‖ ≤ 13 / 500 * ‖linearResponse f‖ :=
  (relative_iff_defect (by norm_num : (0 : ℝ) ≤ 13 / 500)).mpr
    (defect_uTilde.trans (by norm_num [Z0c, Z1c, Z2c, r0])) f

private theorem norm_truncation_error :
    ‖Aop ∘L Λ - headProj (𝕜 := ℂ) H ∘L (Aop ∘L Λ)‖ ≤ (1 / 122 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  change ‖Aop (Λ w) - headProj (𝕜 := ℂ) H (Aop (Λ w))‖ ≤ _
  have ht : Aop (Λ w) - headProj (𝕜 := ℂ) H (Aop (Λ w)) = tailProj (𝕜 := ℂ) H (Aop (Λ w)) := by
    rw [tailProj_eq_one_sub, sub_apply, one_apply_eq_self]
  rw [ht, tailProj_Aop, norm_neg]
  exact norm_tail_Lam_le w

private theorem not_denseRange_of_omitted {B : X →L[ℂ] X} (k : ℤ)
    (h : ∀ x, toRealSeq (B x) k = 0) : ¬ DenseRange B := by
  intro hd
  have hc : Continuous (fun x : X => toRealSeq x k) :=
    (WeightedLp.coeffCLM (𝕜 := ℂ) k : WeightedLp ℤ (geomFiberZ ℂ ν₆₅) ⊤ →L[ℂ] ℂ).continuous.comp
      (lpOneAlg.toLinf (𝕜 := ℂ)).continuous
  have he : toRealSeq (e k) k = 0 :=
    hd.induction_on (p := fun y : X => toRealSeq y k = 0) (e k)
      (isClosed_eq hc continuous_const) h
  simp [e, toRealSeq_single] at he

private theorem dense_of_relative {C : X →L[ℂ] X} {q : ℝ} (hq : 0 ≤ q) (h : q < 1)
    (he : ∀ f, ‖linearResponse f - C f‖ ≤ q * ‖linearResponse f‖) : DenseRange C := by
  obtain ⟨V, ⟨-, hv⟩, -⟩ := (Response.relative_iff_existsUnique linearResponse.toLinearMap
    C.toLinearMap denseRange_linearResponse hq h).mp he
  have eq : (C : X → X) = V ∘ linearResponse := funext fun f => (hv f).symm
  rw [eq]
  exact V.surjective.denseRange.comp denseRange_linearResponse V.continuous

/-- Missing even one output coordinate rules out strict relative accuracy. -/
theorem no_relative_of_omitted {C : X →L[ℂ] X} (k : ℤ)
    (hc : ∀ f, toRealSeq (C f) k = 0) {q : ℝ} (hq : 0 ≤ q) (h : q < 1) :
    ¬ ∀ f, ‖linearResponse f - C f‖ ≤ q * ‖linearResponse f‖ :=
  fun he => not_denseRange_of_omitted k hc (dense_of_relative hq h he)

/-- Keeping only the 21 returned forcing modes gives a small absolute
error on the exact response but cannot give any strict relative error. -/
theorem truncation_contrast :
    let C := (Mₛ).inverse.comp (headProj (𝕜 := ℂ) H ∘L Bₛ)
    ‖linearResponse - C‖ ≤ 1 / 118 ∧
    ∀ q : ℝ, 0 ≤ q → q < 1 → ¬ ∀ f, ‖linearResponse f - C f‖ ≤ q * ‖linearResponse f‖ := by
  intro C
  constructor
  · unfold linearResponse C
    rw [← ContinuousLinearMap.comp_sub]
    exact (Response.solve norm_truncation_error defect_uTilde strict_defect).2.1.trans
      (by norm_num [Z0c, Z1c, Z2c, r0])
  · intro q hq h he
    have hd : DenseRange ((Mₛ).comp C) :=
      dense_comp returned_solve.1.surjective (dense_of_relative hq h he)
    refine not_denseRange_of_omitted (B := (Mₛ).comp C) 11 (fun f => ?_) hd
    change toRealSeq (Mₛ ((Mₛ).inverse (headProj (𝕜 := ℂ) H (Bₛ f)))) 11 = 0
    have h11 : (11 : ℤ) ∉ H := fun hk => (by decide : ¬ (11 : ℤ) ≤ 10) (mem_H.mp hk).2
    rw [returned_solve.1.self_apply_inverse, toRealSeq_headProj, ite_eq_right h11]

end FourierExponential

end
