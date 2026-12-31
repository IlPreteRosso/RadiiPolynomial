import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Joukowski
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.Realization
import RadiiPolynomial.Analysis.SequenceSpace.Legendre.ShiftBound

/-!
# From Legendre to Chebyshev series

The bounded generator criterion of `Series.realize` reduces this change of basis
to the growth of Legendre polynomials at the Joukowski generator. The two shifts
are inverse in the ambient Laurent algebra. Their half-sum belongs to its
reflection-fixed subalgebra, where physical evaluation is multiplicative.

For the connection-column criterion compare Lasser–Perreiter (2010),
Lemma 2.1 and Theorem 2.2. Here the two-shift estimate supplies the
weighted columns without an explicit change-of-basis table.
-/

noncomputable section
namespace RadiiPolynomial.CrossGeometry
open Legendre

variable (ν : PosReal) [Fact (1 ≤ (ν : ℝ))]

/-- Physical evaluation reads the half-sum of the two shifts as the coordinate. -/
@[simp] theorem symmetricEvalCharacter_joukowskiGenSymm (t : ℝ) (ht : |t| ≤ 1) :
    l1Chebyshev.symmetricEvalCharacter ν t ht (joukowskiGenSymm ν) = t := by
  change l1Chebyshev.eval (joukowskiGen ν) t = t
  rw [joukowskiGen, l1Chebyshev.eval_smul, l1Chebyshev.eval, tsum_eq_single 0]
  · norm_num [l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_single, Polynomial.Chebyshev.T_one]
    ring
  · intro n hn
    rw [l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_single, l1Chebyshev.toSeq_single,
      ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_mul]

/-- The even algebra is the closed fixed set of continuous symmetrization. -/
theorem completeSpace_symmetricSubalgebra : CompleteSpace (l1Chebyshev.symmetricSubalgebra ν) := by
  refine completeSpace_coe_iff_isComplete.mpr (IsClosed.isComplete ?_)
  have hs : (l1Chebyshev.symmetricSubalgebra ν : Set (l1Chebyshev ν)) =
      {a | l1Chebyshev.symmetrize_CLM a = a} := by
    ext a
    constructor
    · exact l1Chebyshev.symmetrize_eq_self_of_isSymmetric a
    · intro h
      change a.IsSymmetric
      rw [← h]
      exact l1Chebyshev.symmetrize_isSymmetric a
  rw [hs]
  exact isClosed_eq l1Chebyshev.symmetrize_CLM.continuous continuous_id

/-- Column bound in the symmetric algebra, proved using both ambient shifts. -/
theorem norm_evalRecurrence_joukowskiGenSymm_le
    [Module ℚ (l1Chebyshev.symmetricSubalgebra ν)] (n : ℕ) :
    ‖evalRecurrence (joukowskiGenSymm ν) n‖ ≤ (ν : ℝ) ^ n := by
  let : Module ℚ (l1Chebyshev ν) := Module.compHom _ (algebraMap ℚ ℝ)
  change ‖(l1Chebyshev.symmetricSubalgebra ν).val (evalRecurrence (joukowskiGenSymm ν) n)‖ ≤ _
  rw [map_evalRecurrence]
  let e (i : ℤ) : l1Chebyshev ν := l1Chebyshev.single i 1
  have hi : e 1 * e (-1) = 1 := by
    unfold e
    rw [lpOneAlg.single_mul_single, add_neg_cancel, mul_one, lpOneAlg.one_eq_single_zero]
  apply norm_evalRecurrence_half_add_le (A := l1Chebyshev ν) (norm_one.le) (e 1) (e (-1)) _ _
    hi ((mul_comm _ _).trans hi) n
  all_goals simp [e, l1Chebyshev.norm_single]

private abbrev evenRationals : Module ℚ (l1Chebyshev.symmetricSubalgebra ν) :=
  Module.compHom _ (algebraMap ℚ ℝ)

attribute [local instance] completeSpace_symmetricSubalgebra evenRationals

variable {w : ℕ → ℝ} [PosWeight w] [GauntWeight w] [WeightFloor w]
    (hw : ∀ n, (ν : ℝ) ^ n ≤ w n)

/-- A source weight dominating the geometric bound suffices for a contractive map
sending the first Legendre polynomial to the coordinate in the symmetric Laurent model. -/
def legendreToChebyshev : Series ℝ w →A[ℝ] l1Chebyshev.symmetricSubalgebra ν :=
  Series.realize w (joukowskiGenSymm ν) 1
    (fun n => by rw [one_mul]; exact (norm_evalRecurrence_joukowskiGenSymm_le ν n).trans (hw n))

/-- The original Legendre norm controls the new coefficients. -/
theorem norm_legendreToChebyshev_le (x : Series ℝ w) :
    ‖legendreToChebyshev ν hw x‖ ≤ ‖x‖ := by
  unfold legendreToChebyshev
  rw [← one_mul ‖x‖]
  apply Series.norm_realize_le

/-- The map is determined by this value by `Series.hom_ext`. -/
@[simp] theorem legendreToChebyshev_generator :
    legendreToChebyshev ν hw (Series.atom 1) = joukowskiGenSymm ν :=
  Series.realize_generator _ _ _ _

/-- The embedding preserves evaluation on the entire closed interval. -/
theorem symmetricEvalCharacter_legendreToChebyshev (t : ℝ) (ht : |t| ≤ 1)
    (x : Series ℝ w) :
    l1Chebyshev.symmetricEvalCharacter ν t ht (legendreToChebyshev ν hw x) = Series.evaluate t ht x :=
  Series.observe_real _ _ _ _
    (by rw [legendreToChebyshev_generator, symmetricEvalCharacter_joukowskiGenSymm]) x

/-- Interval evaluations separate the source, so equality of the images suffices. -/
theorem legendreToChebyshev_injective : Function.Injective (legendreToChebyshev ν hw) := by
  intro x y h
  exact Series.evaluate_ext fun t ht => by
    rw [← symmetricEvalCharacter_legendreToChebyshev ν hw,
      ← symmetricEvalCharacter_legendreToChebyshev ν hw, h]

/-- The operator norm attains the contractive bound on the constant polynomial. -/
theorem norm_legendreToChebyshev (h₀ : w 0 = 1) :
    ‖(legendreToChebyshev ν hw).toContinuousLinearMap‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    exact norm_legendreToChebyshev_le ν hw x
  · have h := (legendreToChebyshev ν hw).toContinuousLinearMap.le_opNorm (Series.atom 0)
    change ‖legendreToChebyshev ν hw (Series.atom 0)‖ ≤ _ at h
    rw [Series.norm_atom_eq, h₀, mul_one] at h
    change ‖legendreToChebyshev ν hw 1‖ ≤ _ at h
    rwa [map_one, norm_one] at h

end RadiiPolynomial.CrossGeometry
