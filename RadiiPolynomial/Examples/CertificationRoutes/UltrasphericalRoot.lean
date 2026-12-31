import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Realization
import RadiiPolynomial.Applications.Algebra.SquareRoot
import RadiiPolynomial.Examples.CertificationRoutes.TaylorSquareObstruction

/-!
# One polynomial, two algebras at geometric weight two

In the normalized second-kind basis, 4t² − 1 is three times the second mode.
The ordinary Taylor algebra with the very same sequence norm admits no square
root of the perturbed constant. Both calculations use the same polynomial.
-/

noncomputable section

namespace RadiiPolynomial.Examples.CertificationRoutes.UltrasphericalRoot

open Recurrence MvPolyBridge

/-- The geometric base is held fixed in both interpretations. -/
def radius : PosReal := ⟨2, by norm_num⟩

/-- The modes are normalized at one. The second mode is (4t² − 1)/3. -/
def model : Model (ultraspherical 2) (fun n => (radius : ℝ)^n) :=
  Model.geometric _ (ultraspherical_zero _) (ultraspherical_monotone (by norm_num))
    (ultraspherical_le_half (by norm_num)) (ν := 2) (by norm_num) (fun _ => rfl)

/-- Rational input, independent of its interpretation. -/
def data : CompPoly 1 :=
  .add (.C 1) (.smul (1/16) (.sub (.smul 4 (.mul (.X 0) (.X 0))) (.C 1)))

private theorem data_eq {A : Type*} [CommRing A] [Algebra ℝ A] (t : A) :
    data.evalBanach ![t] = 1 + (1/16 : ℝ) • ((4 : ℝ) • (t*t) - 1) := by
  norm_num [data, CompPoly.evalBanach]

/-- On raw Taylor data the same polynomial has no square root in the space. -/
theorem no_taylor :
    ¬ ∃ x : l1Weighted radius, x * x = data.evalBanach ![lpOneAlg.single 1 (1:ℝ)] := by
  simp only [data_eq]
  exact no_taylor_square radius (by
    change Real.sqrt 15 / 2 < 2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)])

/-- The signed subtraction cancels the constant term of four times the square. -/
theorem input_eq :
    data.evalBanach ![model.basis 1] = 1 + (3/16 : ℝ) • model.basis 2 := by
  rw [data_eq, model.generator_mul_basis, show ultraspherical 2 1 = 1/4 by
    norm_num [ultraspherical]]
  norm_num [smul_add, smul_smul]

/-- A square root in the chosen series algebra, with uniqueness in the closed ball. -/
theorem certificate :
    ∃ x : model.Series, x * x = data.evalBanach ![model.basis 1] ∧
      ‖x - 1‖ ≤ 3/5 ∧
      ∀ y : model.Series, ‖y - 1‖ ≤ 3/4 → y * y = data.evalBanach ![model.basis 1] → y = x := by
  let a : model.Series := (1/2 : ℝ) • (1 : model.Series)
  have hY : ‖a * (1 * 1 - data.evalBanach ![model.basis 1])‖ ≤ 3/8 := by
    rw [input_eq, one_mul, sub_add_cancel_left, show a = (1/2 : ℝ) • (1 : model.Series) from rfl,
      smul_mul_assoc, one_mul, norm_smul, norm_neg, norm_smul, Model.norm_basis]
    norm_num [radius, PosReal.toReal]
  have hZ : ‖1 - 2 * a * 1‖ ≤ 0 := by
    rw [mul_one, two_mul]
    simp only [a, ← add_smul]
    norm_num
  have hC : ‖a‖ ≤ 1/2 := by norm_num [a, norm_smul]
  obtain ⟨x, _, eq, err, uniq⟩ := SquareRoot.exists_radial_closed
    (r := 3/4) (by norm_num) hY hZ hC (by norm_num)
  exact ⟨x, eq, by norm_num at err ⊢; exact err,
    fun y hy => uniq y (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))⟩

private theorem weight (n : ℕ) : 1 ≤ (radius : ℝ)^n :=
  one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)

/-- One coefficient sequence u with ∑ |uₙ| 2ⁿ ≤ 3/5, read in the normalized second-kind
modes, sums to √(1 + (4t² − 1)/16) − 1 at every point of the closed interval. -/
theorem positive_branch :
    ∃ u : ℕ → ℝ, (∃ m : ℝ, HasSum (fun n => |u n| * (2 : ℝ)^n) m ∧ m ≤ 3/5) ∧
      ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n => u n * mode (ultraspherical 2) t n)
        (Real.sqrt (1 + (4 * t^2 - 1)/16) - 1) := by
  obtain ⟨x, hx, err, _⟩ := certificate
  refine ⟨lpOneAlg.toRealSeq (x - 1).raw, ⟨_, hasSum_abs_coeff (x - 1).raw, err⟩, ?_⟩
  intro t ht
  let s : Set.Icc (-1:ℝ) 1 := ⟨t, abs_le.mp ht⟩
  have h0 := ultraspherical_zero 2
  have hh := ultraspherical_le_half (d := 2) (by norm_num)
  let E := model.eval h0 hh weight s
  have gen : E (model.basis 1) = t := model.eval_generator h0 hh weight s
  have eq : E x ^ 2 = 1 + (4 * t^2 - 1)/16 := by
    rw [sq, ← map_mul, hx]
    have h := CompPoly.map_evalBanach E.toAlgHom data ![model.basis 1]
    rw [show (fun i => E.toAlgHom (![model.basis 1] i)) = ![t] by
      funext i; fin_cases i; exact gen, data_eq (A := ℝ)] at h
    refine h.trans ?_
    simp only [smul_eq_mul]
    ring
  have hn : |E x - 1| ≤ 3/5 := by
    rw [← Real.norm_eq_abs, ← map_one E, ← map_sub]
    exact (model.norm_eval_le h0 hh weight s _).trans err
  have hsum := model.hasSum_eval h0 hh weight s (x - 1)
  rw [← eq, Real.sqrt_sq (by linarith [(abs_le.mp hn).1] : 0 ≤ E x)]
  rw [map_sub, map_one] at hsum
  exact hsum

end RadiiPolynomial.Examples.CertificationRoutes.UltrasphericalRoot
