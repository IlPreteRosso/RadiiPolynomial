import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Realization
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Basic
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.WeightedIntegral
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

/-!
# Checks on the product and observation boundaries

The same raw atoms support two different squares. A second control checks that
the least-radius statement also handles a head containing every index.
-/

noncomputable section

namespace RadiiPolynomial.Tests.RecurrenceIntegration

open Recurrence WeightedBasis MvPolyBridge lpOneAlg

/-- Even when the raw coefficient space has a ring, evaluation uses the model's
product if operands stay in the model until the result is read. -/
theorem two_squares (ν : PosReal)
    (M : Model (ultraspherical 1) (fun n => (ν : ℝ)^n)) :
    let p : CompPoly 1 := .mul (.X 0) (.X 0)
    let x := M.basis 1
    lpOneAlg.toRealSeq (p.evalBanach ![x]).raw 0 = 1/3 ∧
      lpOneAlg.toRealSeq (p.evalBanach ![x.raw]) 0 = 0 := by
  change toRealSeq (M.basis 1 * M.basis 1).raw 0 = _ ∧
    toRealSeq ((M.basis 1).raw * (M.basis 1).raw) 0 = _
  rw [Model.raw_mul, Model.raw_basis, M.isProduct.gen]
  norm_num [generatorColumn, ultraspherical, atom, single_mul_single, toRealSeq_single,
    toRealSeq_add, toRealSeq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Polynomial substitution commutes with realization, with no separate proof by
induction on the expression in a particular family. -/
theorem realization {w c : ℕ → ℝ} [PosWeight w] (M : Model c w)
    (h0 : c 0 = 0) (hh : ∀ n, c n ≤ 1/2) (hw : ∀ n, 1 ≤ w n)
    {k : ℕ} (p : CompPoly k) (x : Fin k → M.Series) (t : Set.Icc (-1:ℝ) 1) :
    M.realize h0 hh hw (p.evalBanach x) t =
      p.evalBanach (fun i => M.realize h0 hh hw (x i) t) := by
  simp_rw [M.realize_apply]
  exact CompPoly.map_evalBanach (M.eval h0 hh hw t).toAlgHom p x

/-- Unit normalization is additional data. Even a constant weight two
admits the selected product but the unit then has norm two. -/
theorem unnormalized :
    let w := fun _ : ℕ => (2:ℝ)
    let _ : PosWeight w := ⟨fun _ => by norm_num⟩
    ∃ M : Model (ultraspherical 1) w, ‖(1 : M.Series)‖ = 2 ∧
      (M.basis 0).raw = atom w 0 := by
  intro w hw
  let M : Model (ultraspherical 1) w :=
    Model.ofRow _ (ultraspherical_zero _) (ultraspherical_monotone (by norm_num))
      (ultraspherical_le_half (by norm_num)) monotone_const (by intros; norm_num [w])
  refine ⟨M, ?_, ?_⟩
  · rw [← M.basis_zero, M.norm_basis]
  · rw [M.basis_zero, M.raw_one]

/-- A known head and zero remainder allow radius zero. No maximizing atom is needed. -/
theorem exact_head {I : Type*} [DecidableEq I] {w : I → ℝ} [PosWeight w]
    (H : Finset I) (F : Space w →L[ℝ] ℝ) (a : Space w)
    (ha : headProj (𝕜 := ℝ) H a = a) :
    IsLeast {r : ℝ | ∃ z : ℝ, ∀ x : Space w, headProj (𝕜 := ℝ) H x = a →
      ‖tailProj (𝕜 := ℝ) H x‖ ≤ 0 → ‖F x - z‖ ≤ r} 0 := by
  constructor
  · refine ⟨F a, fun x hx ht => ?_⟩
    simpa only [zero_mul] using observation_enclosure H F hx ht
  · rintro r ⟨z, h⟩
    simpa only [zero_mul] using observation_radius_le H F ha le_rfl h

/-- On a finite full head, the omitted operator norm is zero even for positive budgets. -/
theorem no_omission {I : Type*} [Fintype I] [DecidableEq I] {w : I → ℝ} [PosWeight w]
    (F : Space w →L[ℝ] ℝ) : ‖F.comp (tailProj (𝕜 := ℝ) Finset.univ)‖ = 0 :=
  le_antisymm ((observation_norm_le_iff _ F le_rfl).mpr (by simp)) (norm_nonneg _)

/-- Without monotonicity the first omitted even mode need not set the price. -/
theorem nonmonotone_weight :
    let w := fun i : ℕ => if i = 2 then (100:ℝ) else 1
    ChebyshevIntegral.tailConstant 1 / w (ChebyshevIntegral.firstEven 1) <
      |ChebyshevIntegral.moment 4| / w 4 := by
  norm_num [ChebyshevIntegral.tailConstant, ChebyshevIntegral.firstEven,
    ChebyshevIntegral.moment]

/-- The weighted price specializes to the original criterion at unit weight. -/
theorem unit_weight (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ChebyshevIntegral.tailConstant N ≤ C ↔
      ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+N)|) m →
        |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read ChebyshevIntegral.mode a x) -
         ∑ i ∈ Finset.range N, a i * ChebyshevIntegral.moment i| ≤ m * C := by
  simpa only [div_one, mul_one] using ChebyshevIntegral.weighted_error_le_iff
    (w := fun _ => 1) (fun _ => le_rfl) monotone_const N hC

/-- The omitted columns approach a half, but none has that price.
The least radius is still forced for every prescribed head and every centre. -/
theorem no_max_column (H : Finset ℕ) :
    ∃ F : Space (fun _ : ℕ => (1:ℝ)) →L[ℝ] ℝ,
      (∀ n, ‖F (atom _ n)‖ < 1/2) ∧
      ∀ a, headProj (𝕜 := ℝ) H a = a →
        IsLeast {r : ℝ | ∃ z : ℝ, ∀ x, headProj (𝕜 := ℝ) H x = a →
          ‖tailProj (𝕜 := ℝ) H x‖ ≤ 1 → ‖F x - z‖ ≤ r} (1/2) := by
  have h (n : ℕ) : ‖ultraspherical 1 n‖ < 1/2 := by
    rw [Real.norm_eq_abs, ultraspherical, abs_of_nonneg (by positivity),
      div_lt_iff₀ (by positivity)]
    linarith
  have b (n : ℕ) : ‖ultraspherical 1 n‖ ≤ (1/2 : ℝ) * 1 := by
    rw [mul_one]
    exact (h n).le
  let F := ofColumns (w := fun _ => 1) b
  have fe (n) : F (atom _ n) = ultraspherical 1 n := ofColumns_atom b n
  refine ⟨F, fun n => by rw [fe]; exact h n, ?_⟩
  have eq : ‖F.comp (tailProj (𝕜 := ℝ) H)‖ = 1/2 := by
    apply le_antisymm
    · exact (observation_norm_le_iff H F (by norm_num : (0:ℝ) ≤ 1/2)).mpr
        fun i _ => by rw [fe]; exact b i
    · refine le_of_tendsto (tendsto_ultraspherical 1) ?_
      filter_upwards [Filter.eventually_gt_atTop (H.sup id)] with n hn
      have hn' : n ∉ H := fun hm => hn.not_ge (Finset.le_sup (f := id) hm)
      have hc := (observation_norm_le_iff H F (norm_nonneg _)).mp le_rfl n hn'
      rw [fe, Real.norm_eq_abs, mul_one] at hc
      exact (le_abs_self _).trans hc
  intro a ha
  constructor
  · refine ⟨F a, fun x hx ht => ?_⟩
    simpa only [eq, one_mul] using observation_enclosure H F hx ht
  · rintro r ⟨z, cover⟩
    simpa only [eq, one_mul] using observation_radius_le H F ha zero_le_one cover

end RadiiPolynomial.Tests.RecurrenceIntegration
