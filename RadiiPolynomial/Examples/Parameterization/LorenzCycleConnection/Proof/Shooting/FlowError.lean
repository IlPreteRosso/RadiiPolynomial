import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.LocalFlow

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A posteriori local error from polynomial residuals on normalized time.
The actual trajectory existence is the archived tube theorem. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Set Metric

def unitTime : Set ℝ := Icc 0 1

theorem unit_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e e' : ℝ → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hzero : e 0=0)
    (hd : ∀ t ∈ unitTime, HasDerivWithinAt e (e' t) unitTime t)
    (hb : ∀ t ∈ unitTime, ‖e' t‖ ≤ 3*‖e t‖+ε)
    {t : ℝ} (ht : t ∈ unitTime) : ‖e t‖ ≤ 9*ε := by
  have hright (s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
      HasDerivWithinAt e (e' s) (Ici s) s :=
    (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 3) (ε := ε)
    (fun s hs => (hd s hs).continuousWithinAt) hright (by simp [hzero])
    (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  have hExp : Real.exp (3*t) ≤ 27 := by
    calc
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith [ht.2])
      _ = Real.exp 1 ^ 3 := by simp [← Real.exp_natCast_mul]
      _ ≤ 27 := by
        have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
        exact h.trans_eq (by norm_num)
  simp only [sub_zero,gronwallBound_of_K_ne_0 (by norm_num : (3:ℝ)≠0),zero_mul,zero_add] at hg
  have he : (ε/3)*(Real.exp (3*t)-1) ≤ (ε/3)*27 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith only [hg,he]

/-- Compare the exact scaled Lorenz solution on the archived tube with
a path having a bounded differential residual on the same time interval. -/
theorem segment_residual_error
    (j : Fin 160) {u p p' : ℝ → Spatial} {h ε : ℝ}
    (h₀ : 0≤h) (h₁ : h≤(timeCapQ:ℝ)) (hε : 0≤ε)
    (hinit : u 0=p 0)
    (hu : ∀ t ∈ unitTime, HasDerivWithinAt u (h • lorenz (u t)) unitTime t ∧
      u t ∈ closedBall (nodeCenter j) (tubeRadius j:ℝ))
    (hp : ∀ t ∈ unitTime, HasDerivWithinAt p (p' t) unitTime t ∧ ∀ i, |p t i|≤64)
    (hres : ∀ t ∈ unitTime, ‖p' t - h • lorenz (p t)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ unitTime) :
    ‖u t - p t‖ ≤ 9*ε := by
  let cube : Set Spatial := {v | ∀ i, |v i|≤64}
  have hLip : LipschitzOnWith 160 lorenz cube := lorenz_lipschitz_on (fun _ hv => hv)
  apply unit_error_le hε (e := fun s => u s-p s) (e' := fun s => h • lorenz (u s)-p' s)
    (sub_eq_zero.mpr hinit) (fun s hs => (hu s hs).1.sub (hp s hs).1) _ ht
  intro s hs
  have hdiff : ‖lorenz (u s)-lorenz (p s)‖ ≤ 160*‖u s-p s‖ := by
    simpa only [dist_eq_norm,NNReal.coe_ofNat] using
      hLip.dist_le_mul (u s) (nodeTube_le j (hu s hs).2) (p s) (hp s hs).2
  calc
    _ = ‖h • (lorenz (u s)-lorenz (p s)) - (p' s - h • lorenz (p s))‖ := by
          rw [smul_sub]
          congr 1
          abel
    _ ≤ ‖h • (lorenz (u s)-lorenz (p s))‖+‖p' s - h • lorenz (p s)‖ := norm_sub_le _ _
    _ ≤ 3*‖u s-p s‖+ε := by
      rw [norm_smul,Real.norm_of_nonneg h₀]
      refine add_le_add ((mul_le_mul_of_nonneg_left hdiff h₀).trans ?_) (hres s hs)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_num [timeCapQ] at h₁
      linarith

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
