import RadiiPolynomial.Analysis.Norm.ConvolutionBound
import RadiiPolynomial.Analysis.Norm.Exponential
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.SymbolAction

/-!
# Coefficientwise majorants in the unit-weight `ℓ¹` algebra

`Dom w a b` says `|a_k| ≤ w_k b_k` for every `k`. For a weight with `w_i w_j ≤ w_(i+j)` and
`1 ≤ w_0` it passes to products
(`DiscreteConvolution.norm_addRingConvolution_le_of_norm_le_mul`), powers, differences of powers and
convergent series. The majorant `b` does not contain the weight. In this example the weight is
`exp (-α |k| t)`, so one majorant serves all times.
-/

open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Nat

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

section General

variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]

/-- An element of the l1 carrier from a family with summable norms. -/
def mkOf (f : ∀ m, E m) (hf : Summable fun m => ‖f m‖) : lpOneAlg M E :=
  ⟨⟨f, memℓp_gen (by simpa using hf)⟩⟩

theorem norm_mkOf (f : ∀ m, E m) (hf : Summable fun m => ‖f m‖) :
    ‖mkOf f hf‖ = ∑' m, ‖f m‖ := norm_eq_tsum _

end General

/-- The unit-weight l1 convolution algebra. -/
abbrev Alg (I 𝕜 : Type*) [NormedField 𝕜] := lpOneAlg I (WeightedScalar 𝕜 (unitWeight (M := I)))

section Coeff

variable {I 𝕜 : Type*} [RCLike 𝕜]

theorem summable_coeff (a : Alg I 𝕜) : Summable fun k => ‖toRealSeq a k‖ :=
  summable_norm_toRealSeq (fun _ => by rw [WeightedScalar.fiberTrivialization_weight]) a

end Coeff

/-- `|a_k| ≤ w_k b_k` for every `k`. -/
def Dom {I : Type*} (w : I → ℝ) (a : Alg I ℂ) (b : Alg I ℝ) : Prop :=
  ∀ k, ‖toRealSeq a k‖ ≤ w k * toRealSeq b k

/-- A positive weight with `1 ≤ w_0` and `w_i w_j ≤ w_(i+j)`. -/
structure DecayWeight {I : Type*} [AddMonoid I] (w : I → ℝ) : Prop where
  pos : ∀ k, 0 < w k
  zero : 1 ≤ w 0
  mul_le : ∀ i j, w i * w j ≤ w (i + j)

section Dom

variable {I : Type*} {w : I → ℝ} {a a' : Alg I ℂ} {b b' d : Alg I ℝ}

theorem Dom.nonneg (hw : ∀ k, 0 < w k) (h : Dom w a b) (k : I) : 0 ≤ toRealSeq b k :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h k)) (hw k)

theorem Dom.add (h : Dom w a b) (h' : Dom w a' b') : Dom w (a + a') (b + b') := fun k => by
  rw [toRealSeq_add, toRealSeq_add, Pi.add_apply, Pi.add_apply, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h k) (h' k))

theorem Dom.smul (h : Dom w a b) {c : ℝ} (hc : 0 ≤ c) : Dom w ((c : ℂ) • a) (c • b) := fun k => by
  rw [toRealSeq_smul, toRealSeq_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hc, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h k) hc

variable [AddCommMonoid I]

theorem Dom.mul (hw : DecayWeight w) (h : Dom w a b) (h' : Dom w a' b') :
    Dom w (a * a') (b * b') := fun k => by
  rw [toRealSeq_mul_fun, toRealSeq_mul_fun]
  exact DiscreteConvolution.norm_addRingConvolution_le_of_norm_le_mul hw.mul_le h h'
    (h.nonneg hw.pos) (h'.nonneg hw.pos) (summable_coeff b).of_norm (summable_coeff b').of_norm k

variable [DecidableEq I]

theorem Dom.one (hw : DecayWeight w) : Dom w 1 1 := fun k => by
  rw [one_eq_single_zero, one_eq_single_zero, toRealSeq_single, toRealSeq_single]
  by_cases hk : k = 0
  · subst hk; simpa using hw.zero
  · simp [hk]

theorem Dom.pow (hw : DecayWeight w) (h : Dom w a b) (n : ℕ) : Dom w (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Dom.one hw
  | succ n ih => simpa only [pow_succ] using ih.mul hw h

/-- The majorant of `a ^ n - a' ^ n`. -/
def powDiff (b b' d : Alg I ℝ) : ℕ → Alg I ℝ
  | 0 => 0
  | n + 1 => b ^ n * d + powDiff b b' d n * b'

theorem Dom.pow_sub (hw : DecayWeight w) (h : Dom w a b) (h' : Dom w a' b')
    (hd : Dom w (a - a') d) (n : ℕ) : Dom w (a ^ n - a' ^ n) (powDiff b b' d n) := by
  induction n with
  | zero => intro k; simp [powDiff, toRealSeq_zero]
  | succ n ih =>
    have e : a ^ (n + 1) - a' ^ (n + 1) = a ^ n * (a - a') + (a ^ n - a' ^ n) * a' := by ring
    rw [e]
    exact ((h.pow hw n).mul hw hd).add (ih.mul hw h')

theorem norm_powDiff_le {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (hb' : ‖b'‖ ≤ ρ) (n : ℕ) :
    ‖powDiff b b' d (n + 1)‖ ≤ (n + 1) * ρ ^ n * ‖d‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hb
  have hp (n : ℕ) : ‖b ^ n * d‖ ≤ ρ ^ n * ‖d‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hb n)) (norm_nonneg _))
  induction n with
  | zero => simp [powDiff]
  | succ n ih =>
    refine (norm_add_le _ _).trans ((add_le_add (hp (n + 1)) ((norm_mul_le _ _).trans
      (mul_le_mul ih hb' (norm_nonneg _) (by positivity)))).trans_eq ?_)
    push_cast
    ring

/-- Majorants pass to convergent series. -/
theorem Dom.hasSum {p : ℕ → Alg I ℂ} {s : Alg I ℂ} {q : ℕ → Alg I ℝ} (hp : HasSum p s)
    (hq : Summable fun n => ‖q n‖) (h : ∀ n, Dom w (p n) (q n)) : Dom w s (∑' n, q n) :=
  fun k => (hp.mapL (coeffCLM (𝕜 := ℂ) k)).norm_le_of_bounded
    ((hq.of_norm.hasSum.mapL (coeffCLM (𝕜 := ℝ) k)).mul_left (w k)) fun n => h n k

end Dom

variable {I : Type*} [AddCommMonoid I] [DecidableEq I]

/-! ### The exponential without its terms of degree 0 and 1 -/

/-- `G a = exp a - 1 - a`. -/
def G (a : Alg I ℂ) : Alg I ℂ := NormedSpace.exp a - 1 - a

theorem hasSum_G (a : Alg I ℂ) :
    HasSum (fun n : ℕ => (((((n + 2)! : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • a ^ (n + 2)) (G a) := by
  have h := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a)
  have e : NormedSpace.exp a - ∑ i ∈ Finset.range 2, ((i ! : ℂ))⁻¹ • a ^ i = G a := by
    simp [Finset.sum_range_succ, G, sub_sub]
  rw [e] at h
  exact h.congr_fun fun n => by push_cast; rfl

/-- The majorant of `G a`. -/
def majG (b : Alg I ℝ) : Alg I ℝ := ∑' n : ℕ, (((n + 2)! : ℕ) : ℝ)⁻¹ • b ^ (n + 2)

/-- The majorant of `G a - G a'`. -/
def majD (b b' d : Alg I ℝ) : Alg I ℝ :=
  ∑' n : ℕ, (((n + 2)! : ℕ) : ℝ)⁻¹ • powDiff b b' d (n + 2)

theorem norm_termG_le {b : Alg I ℝ} {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (n : ℕ) :
    ‖(((n + 2)! : ℕ) : ℝ)⁻¹ • b ^ (n + 2)‖ ≤ ρ ^ (n + (1 + 1)) / ((n + (1 + 1))! : ℕ) := by
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) hb _)) (by positivity)

theorem norm_termD_le {b b' d : Alg I ℝ} {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (hb' : ‖b'‖ ≤ ρ) (n : ℕ) :
    ‖(((n + 2)! : ℕ) : ℝ)⁻¹ • powDiff b b' d (n + 2)‖ ≤
      ρ ^ (n + 1) / ((n + 1)! : ℕ) * ‖d‖ := by
  rw [norm_smul, norm_inv, Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_powDiff_le hb hb' (n + 1)) (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ (n + 1)]
  push_cast
  field_simp

theorem hasSum_expTail (ρ : ℝ) :
    HasSum (fun n : ℕ => ρ ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) (Real.exp ρ - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ρ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [div_eq_inv_mul] using h

theorem norm_majG_le {b : Alg I ℝ} {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (hρ : ρ < 1) :
    ‖majG b‖ ≤ ρ ^ 2 / (2 * (1 - ρ)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hb
  have hs : Summable fun n : ℕ => ρ ^ (n + (1 + 1)) / (((n + (1 + 1))! : ℕ) : ℝ) :=
    (summable_nat_add_iff (1 + 1)).2 (Real.summable_pow_div_factorial ρ)
  refine (tsum_of_norm_bounded hs.hasSum (norm_termG_le hb)).trans
    ((NormHelpers.tsum_pow_div_factorial_tail_le 1 hρ0 (by push_cast; linarith)).trans ?_)
  have h1 : (0 : ℝ) < 1 - ρ := by linarith
  have h3 : (0 : ℝ) < 3 - ρ := by linarith
  have e : ρ ^ (1 + 1) / ((1 + 1)! : ℕ) * ((((1 : ℕ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 2 - ρ)) =
      ρ ^ 2 / 2 * (3 / (3 - ρ)) := by norm_num [Nat.factorial]
  have e' : ρ ^ 2 / (2 * (1 - ρ)) = ρ ^ 2 / 2 * (1 / (1 - ρ)) := by field_simp
  rw [e, e']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ h3 h1]
  linarith

theorem norm_majD_le {b b' d : Alg I ℝ} {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (hb' : ‖b'‖ ≤ ρ) :
    ‖majD b b' d‖ ≤ (Real.exp ρ - 1) * ‖d‖ :=
  tsum_of_norm_bounded ((hasSum_expTail ρ).mul_right ‖d‖) (norm_termD_le hb hb')

theorem dom_G {w : I → ℝ} (hw : DecayWeight w) {a : Alg I ℂ} {b : Alg I ℝ} (h : Dom w a b) :
    Dom w (G a) (majG b) := by
  refine Dom.hasSum (hasSum_G a) ?_ fun n => (h.pow hw _).smul (by positivity)
  exact ((summable_nat_add_iff (1 + 1)).2 (Real.summable_pow_div_factorial ‖b‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_termG_le le_rfl)

theorem dom_G_sub {w : I → ℝ} (hw : DecayWeight w) {a a' : Alg I ℂ} {b b' d : Alg I ℝ}
    (h : Dom w a b) (h' : Dom w a' b') (hd : Dom w (a - a') d) :
    Dom w (G a - G a') (majD b b' d) := by
  refine Dom.hasSum (((hasSum_G a).sub (hasSum_G a')).congr_fun fun n => smul_sub _ _ _) ?_
    fun n => (h.pow_sub hw h' hd _).smul (by positivity)
  exact ((hasSum_expTail (max ‖b‖ ‖b'‖)).summable.mul_right ‖d‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_termD_le (le_max_left _ _) (le_max_right _ _))

theorem continuous_G : Continuous (G : Alg I ℂ → Alg I ℂ) :=
  ((continuous_iff_continuousAt.2 fun x =>
    (hasFDerivAt_exp (𝕂 := ℂ) (x := x)).continuousAt).sub continuous_const).sub continuous_id

end RadiiPolynomial.Examples.Fourier.EpitaxialGrowth

end
