import RadiiPolynomial.Analysis.NormedAlgebra.FiniteTable
import RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import RadiiPolynomial.Applications.Algebra.SquareRoot

/-! # Square roots with an overlapping marking of ℝ × ℝ

The marks are `(1, 1)` and `(2, −1)`. `exact_decoder` extends their
product laws to polynomial expressions in finite rational rows.
`checked_masses` checks the residual, signed defect and multiplier bounds
by kernel reduction. The weighted row mass bounds the decoded maximum
norm, with a strict inequality witnessed by `strict_mass`.

`root` identifies the selected solution as the coordinatewise positive
square root of `(3/2, 3/4)`, unique in the closed ball of radius `1/32`
about `(5/4, 7/8)`. `projected_expression` transports the exact
expression interpretation along an algebra map.
-/

open RadiiPolynomial MvPolyBridge
open scoped BigOperators

namespace RadiiPolynomial.Examples.CertificationRoutes.MarkedSquareRoot

abbrev I := Fin 2
abbrev A := ℝ × ℝ
abbrev Row := I → ℚ

def atoms : I → A := ![(1, 1), (2, -1)]

def columns : I → I → Row :=
  ![![![1, 0], ![0, 1]], ![![0, 1], ![2, 1]]]

theorem atoms_unit : atoms 0 = 1 := rfl

theorem atoms_product (i j : I) :
    atoms i * atoms j = FiniteSynthesis.eval atoms Finset.univ (columns i j) := by
  fin_cases i <;> fin_cases j <;> ext <;>
    norm_num [atoms, columns, FiniteSynthesis.eval, Fin.sum_univ_two]

abbrev decode : Row → A := FiniteTable.decode atoms

theorem exact_decoder : CompPoly.ExactDecoder (FiniteTable.ops 0 columns) decode :=
  FiniteTable.exactDecoder atoms 0 atoms_unit atoms_product

def weights : Row := ![1, 2]

theorem atoms_norm (i : I) : ‖atoms i‖ ≤ (weights i : ℝ) := by
  fin_cases i <;> norm_num [atoms, weights, Prod.norm_def, Real.norm_eq_abs]

abbrev weightedMass : Row → ℚ := FiniteSynthesis.mass Finset.univ weights

theorem norm_decode_le (r : Row) : ‖decode r‖ ≤ (weightedMass r : ℝ) :=
  FiniteSynthesis.norm_eval_le atoms Finset.univ weights r fun i _ => atoms_norm i

def input : Row := ![1, 1 / 4]
def center : Row := ![1, 1 / 8]
def multiplier : Row := ![18 / 35, -2 / 35]

def stored : Fin 3 → Row := ![multiplier, center, input]

def residualExpr : CompPoly 3 :=
  .mul (.X 0) (.sub (.mul (.X 1) (.X 1)) (.X 2))

def defectExpr : CompPoly 3 :=
  .sub (.C 1) (.mul (.smul 2 (.X 0)) (.X 1))

def residual : Row := residualExpr.evalWith (FiniteTable.ops 0 columns) stored

def defect : Row := defectExpr.evalWith (FiniteTable.ops 0 columns) stored

theorem decode_residual :
    decode residual = decode multiplier * (decode center * decode center - decode input) :=
  exact_decoder.evalWith stored residualExpr

theorem decode_defect :
    decode defect = 1 - 2 * decode multiplier * decode center := by
  have h := exact_decoder.evalWith stored defectExpr
  change decode defect =
    algebraMap ℝ A ((1 : ℚ) : ℝ) - ((2 : ℚ) : ℝ) • decode multiplier * decode center at h
  simpa only [Rat.cast_one, Rat.cast_ofNat, map_one, Algebra.smul_def, map_ofNat] using h

theorem entries : residual = (![1 / 70, 3 / 560] : Row) ∧ defect = (![0, 0] : Row) := by
  constructor
  · funext i
    fin_cases i <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel

theorem checked_masses :
    weightedMass residual = 1 / 40 ∧ weightedMass defect = 0 ∧
      weightedMass multiplier = 22 / 35 := by
  decide +kernel

theorem certified_bounds :
    ‖decode multiplier * (decode center * decode center - decode input)‖ ≤ (1 : ℝ) / 40 ∧
      ‖1 - 2 * decode multiplier * decode center‖ ≤ 0 ∧
      ‖decode multiplier‖ ≤ (22 : ℝ) / 35 := by
  rw [← decode_residual, ← decode_defect]
  exact ⟨by simpa [checked_masses.1] using norm_decode_le residual,
    by simpa [checked_masses.2.1] using norm_decode_le defect,
    by simpa [checked_masses.2.2] using norm_decode_le multiplier⟩

theorem input_value : decode input = ((3 / 2, 3 / 4) : A) := by
  ext <;> norm_num [FiniteTable.decode, FiniteSynthesis.eval, input, atoms, Fin.sum_univ_two]

theorem center_value : decode center = ((5 / 4, 7 / 8) : A) := by
  ext <;> norm_num [FiniteTable.decode, FiniteSynthesis.eval, center, atoms, Fin.sum_univ_two]

theorem strict_mass : ‖decode (![1, -1] : Row)‖ = 2 ∧ weightedMass (![1, -1] : Row) = 3 := by
  have h : decode (![1, -1] : Row) = (-1, 2) := by
    ext <;> norm_num [FiniteTable.decode, FiniteSynthesis.eval, atoms, Fin.sum_univ_two]
  rw [h]
  refine ⟨by norm_num [Prod.norm_def, Real.norm_eq_abs], ?_⟩
  decide +kernel

theorem root :
    ∃ x ∈ Metric.closedBall (decode center) ((1 : ℝ) / 32),
      x * x = decode input ∧
      (∀ y ∈ Metric.closedBall (decode center) ((1 : ℝ) / 32), y * y = decode input → y = x) ∧
      x.1 = Real.sqrt (3 / 2) ∧ x.2 = Real.sqrt (3 / 4) := by
  obtain ⟨hY, hZ, hC⟩ := certified_bounds
  obtain ⟨x, hx, hx_eq, _, hu⟩ :=
    SquareRoot.exists_radial_closed (r := (1 : ℝ) / 32)
      (by norm_num) hY hZ hC (by norm_num) (by norm_num)
  refine ⟨x, hx, hx_eq, hu, ?_⟩
  have hdist : ‖x - ((5 / 4, 7 / 8) : A)‖ ≤ (1 : ℝ) / 32 := by
    simpa [center_value, Metric.mem_closedBall, dist_eq_norm] using hx
  have hfirst : |x.1 - 5 / 4| ≤ (1 : ℝ) / 32 :=
    (norm_fst_le (x - ((5 / 4, 7 / 8) : A))).trans hdist
  have hsecond : |x.2 - 7 / 8| ≤ (1 : ℝ) / 32 :=
    (norm_snd_le (x - ((5 / 4, 7 / 8) : A))).trans hdist
  obtain ⟨hf, _⟩ := abs_le.mp hfirst
  obtain ⟨hs, _⟩ := abs_le.mp hsecond
  rw [input_value] at hx_eq
  have hsquare_first : x.1 ^ 2 = 3 / 2 := by simpa [pow_two] using congrArg Prod.fst hx_eq
  have hsquare_second : x.2 ^ 2 = 3 / 4 := by simpa [pow_two] using congrArg Prod.snd hx_eq
  rw [← hsquare_first, ← hsquare_second]
  exact ⟨(Real.sqrt_sq (by linarith)).symm, (Real.sqrt_sq (by linarith)).symm⟩


theorem decode_map {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (r : Row) :
    FiniteTable.decode (f ∘ atoms) r = f (decode r) := by
  simp [FiniteTable.decode, FiniteSynthesis.eval, map_smul]

theorem projected_decoder {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) :
    CompPoly.ExactDecoder (FiniteTable.ops 0 columns) (FiniteTable.decode (f ∘ atoms)) := by
  apply FiniteTable.exactDecoder
  · change f (atoms 0) = 1
    rw [atoms_unit, map_one]
  · intro i j
    change f (atoms i) * f (atoms j) = FiniteTable.decode (f ∘ atoms) (columns i j)
    rw [decode_map, ← map_mul, atoms_product]
    rfl

theorem projected_expression {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) {n : ℕ} (vals : Fin n → Row) (p : CompPoly n) :
    FiniteTable.decode (f ∘ atoms) (p.evalWith (FiniteTable.ops 0 columns) vals) =
      p.evalBanach (fun i => FiniteTable.decode (f ∘ atoms) (vals i)) :=
  (projected_decoder f).evalWith vals p

theorem projected_residual_values :
    FiniteTable.decode (fun k => (atoms k).1) residual = (1 : ℝ) / 40 ∧
      FiniteTable.decode (fun k => (atoms k).2) residual = (1 : ℝ) / 112 := by
  rw [entries.1]
  norm_num [FiniteTable.decode, FiniteSynthesis.eval, atoms, Fin.sum_univ_two]

end RadiiPolynomial.Examples.CertificationRoutes.MarkedSquareRoot
