import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval characters of a normalized recurrence

Continuity of realization and the norm bound come from the scalar recurrence.
Multiplicativity then follows by compatibility with the one generator.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

variable (c : ℕ → ℝ) (t : ℝ)

/-- The normalized modes, with constant one and coordinate t. -/
def mode : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => (t * mode (n+1) - c (n+1) * mode n) / (1-c (n+1))

theorem mode_succ (h0 : c 0 = 0) (hh : ∀ n, c n ≤ 1/2) (n : ℕ) :
    (1-c n)*mode c t (n+1) + c n*mode c t (n-1) = t*mode c t n := by
  cases n with
  | zero => simp [mode, h0]
  | succ n =>
    rw [mode, mul_div_cancel₀ _ (show 1-c (n+1) ≠ 0 by linarith [hh (n+1)])]
    simp

/-- Every mode is bounded in absolute value by one on the closed interval.
The recurrence decreases a quadratic form on consecutive values, even at t = ±1. -/
theorem abs_mode_le_one (h0 : c 0 = 0) (hh : ∀ n, c n ≤ 1/2)
    (ht : |t| ≤ 1) (n : ℕ) : |mode c t n| ≤ 1 := by
  have ht2 : t^2 ≤ 1 := by nlinarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  let p := mode c t
  let E := fun x y : ℝ => (1-t^2)*x^2 + (t*x-y)^2
  have energy : ∀ j, E (p (j+1)) (p j) ≤ 1-t^2 := by
    intro j
    induction j with
    | zero =>
      change E t 1 ≤ _
      unfold E
      apply le_of_eq
      ring
    | succ j ih =>
      let a := c (j+1)
      have hb : a ≤ 1/2 := hh _
      have h : (1-a)*p (j+2) + a*p j = t*p (j+1) := mode_succ c t h0 hh (j+1)
      have hd : p (j+2) - t*p (j+1) = a * (p (j+2)-p j) := by linarith
      have hf : t*p (j+1)-p j = (1-a) * (p (j+2)-p j) := by linarith
      refine le_trans ?_ ih
      rw [show E (p (j+2)) (p (j+1)) =
        (1-t^2)*p (j+1)^2 + (p (j+2)-t*p (j+1))^2 by unfold E; ring]
      unfold E
      rw [hd, hf, mul_pow, mul_pow]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by nlinarith : a^2 ≤ (1-a)^2)
        (sq_nonneg _)) _
  induction n with
  | zero => simp [mode]
  | succ j ih =>
    have h := energy j
    unfold E at h
    rcases ht2.eq_or_lt with he|he
    · rw [show (1-t^2)*p (j+1)^2 + (t*p (j+1)-p j)^2 = (1-t^2)*p j^2 + (p (j+1)-t*p j)^2 by ring,
        he, sub_self, zero_mul, zero_add] at h
      have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
      change |p (j+1)| ≤ 1
      rw [hz, abs_mul, show |t| = 1 by nlinarith [sq_abs t, abs_nonneg t], one_mul]
      exact ih
    · have hs : p (j+1)^2 ≤ 1 := by
        apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
        rw [mul_one]
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
      exact abs_le.mpr ⟨by change -1 ≤ p (j+1); nlinarith, by change p (j+1) ≤ 1; nlinarith⟩

/-- On the closed interval the mode values give a bounded character. No lower bound on
individual backward coefficients is needed. -/
theorem IsProduct.observe {c w : ℕ → ℝ} [PosWeight w] {B : Space w →L[ℝ] Space w →L[ℝ] Space w}
    (hB : IsProduct c B) (h0 : c 0 = 0) (hh : ∀ n, c n ≤ 1/2)
    (hw : ∀ n, 1 ≤ w n) (ht : |t| ≤ 1) :
    ∃ F : Space w →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ F (atom w 0) = 1 ∧ F (atom w 1) = t ∧
      (∀ n, F (atom w n) = mode c t n) ∧ ∀ x y, F (B x y) = F x * F y := by
  have hb : ∀ i, ‖mode c t i‖ ≤ 1 * w i := by
    intro i
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_mode_le_one c t h0 hh ht i).trans (hw i)
  let F := ofColumns hb
  have he : ∀ i, F (atom w i) = mode c t i := ofColumns_atom hb
  have hu : F (atom w 0) = 1 := by rw [he, mode]
  have hg : F (atom w 1) = t := by rw [he, mode]
  refine ⟨F, norm_ofColumns_le hb zero_le_one, hu, hg, he, ?_⟩
  apply hB.map_mul_of_generator (fun n => by linarith [hh n]) F hu
  intro i
  rw [generatorColumn, map_add, map_smul, map_smul, hg, he, he, he]
  exact mode_succ c t h0 hh i

/-- Read an observation directly as the sum of the coefficients times their mode values. -/
theorem hasSum_of_mode {w : ℕ → ℝ} [PosWeight w] (F : Space w →L[ℝ] ℝ)
    (hF : ∀ n, F (atom w n) = mode c t n) (x : Space w) :
    HasSum (fun n => lpOneAlg.toRealSeq x n * mode c t n) (F x) := by
  have h := lpOneAlg.hasSum_single_mapCLM F x
  refine h.congr_fun ?_
  intro i
  rw [← hF, atom, lpOneAlg.single_smul i (lpOneAlg.toRealSeq x i), map_smul, smul_eq_mul]

/-- The evaluations are continuous in the physical variable for every absolutely
summable weighted series. Only their restrictions to the interval enter. -/
theorem continuousOn_of_mode {w : ℕ → ℝ} [PosWeight w] (c : ℕ → ℝ) (F : ℝ → Space w →L[ℝ] ℝ)
    (hn : ∀ t, |t| ≤ 1 → ‖F t‖ ≤ 1)
    (hm : ∀ t, |t| ≤ 1 → ∀ n, F t (atom w n) = mode c t n)
    (u : Space w) : ContinuousOn (fun t => F t u) (Set.Icc (-1) 1) := by
  have hc : ∀ n, Continuous (fun t => mode c t n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [mode, continuous_const]
      | 1 => simp only [mode]; exact continuous_id
      | j+2 =>
        simp only [mode]
        exact ((continuous_id.mul (ih (j+1) (by omega))).sub
          (continuous_const.mul (ih j (by omega)))).div_const _
  have hs : ∀ v ∈ Submodule.span ℝ (Set.range (atom w)),
      ContinuousOn (fun t => F t v) (Set.Icc (-1) 1) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact (hc n).continuousOn.congr (fun t ht => hm t (abs_le.mpr ht) n)
    | zero => simp [continuousOn_const]
    | add x y _ _ ih jh => simp only [map_add]; exact ih.add jh
    | smul a x _ ih => simp only [map_smul]; exact ih.const_smul a
  apply continuousOn_of_uniform_approx_of_continuousOn
  rw [Metric.uniformity_basis_dist_le.forall_iff (by aesop)]
  intro ε hε
  obtain ⟨v, hv, h⟩ := Metric.mem_closure_iff.mp (dense_span_atom (w := w) u) ε hε
  refine ⟨_, hs v hv, ?_⟩
  intro t ht
  rw [dist_eq_norm] at h
  change dist (F t u) (F t v) ≤ ε
  rw [dist_eq_norm, ← map_sub]
  exact ((F t).le_of_opNorm_le (hn t (abs_le.mpr ht)) _).trans (by rw [one_mul]; exact h.le)

end RadiiPolynomial.Recurrence
