import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Numbers
import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Joukowski
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Square root of a polynomial chaos input: the three solver bounds

The carrier is the even subalgebra of the bilateral Chebyshev algebra `l1Chebyshev 1`, with
generator `joukowskiGenSymm 1`. Finite Laurent data complete into this Banach algebra with norm
at most their ℓ¹ mass, so the exact checks of the data give the residual, defect and inverse
bounds `table1_solver_data` and the tail bound of the center. The even subalgebra is complete.
-/

open RadiiPolynomial MvPolyBridge
open scoped BigOperators

noncomputable section

namespace ChaosSquareRoot

/-- The ℓ¹ mass of a finitely supported Laurent polynomial. -/
private def qNorm (a : AddMonoidAlgebra ℚ ℤ) : ℚ := a.coeff.sum fun _ q => |q|

/-- For data with indices in `[-N, N]`, the ℓ¹ mass equals `normOn N`. -/
private theorem qNorm_eq {a : FinCoeff ℤ ℚ} {N : ℕ} (ha : bounded N a) :
    qNorm a.toAddMonoidAlgebra = normOn N a := by
  classical
  unfold qNorm Finsupp.sum normOn
  let m : Fin (2 * N + 1) → ℤ := fun i => (i : ℕ) - (N : ℤ)
  let iMap : Fin (2 * N + 1) ↪ ℤ := ⟨m, by
    intro i j h
    apply Fin.ext
    dsimp [m] at h
    omega⟩
  have hsub : a.toAddMonoidAlgebra.coeff.support ⊆ Finset.univ.map iMap := by
    intro k hk
    have hne : a.toAddMonoidAlgebra.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hrange : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
      by_contra! h
      exact hne (by rw [FinCoeff.coeff_toAddMonoidAlgebra,
        coeff_zero_of_outside a ha (by omega)])
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iMap]
    refine ⟨⟨(k + N).toNat, by omega⟩, ?_⟩
    change (↑((k + N).toNat) : ℤ) - N = k
    omega
  calc
    _ = ∑ k ∈ Finset.univ.map iMap, |a.toAddMonoidAlgebra.coeff k| := by
      apply Finset.sum_subset hsub
      intro k _ hk
      simp [Finsupp.notMem_support_iff.mp hk]
    _ = _ := by simp only [Finset.sum_map, FinCoeff.coeff_toAddMonoidAlgebra]; rfl

/-- The radius one satisfies `1 ≤ ν`. -/
scoped instance factOneLeOne : Fact (1 ≤ ((1 : PosReal) : ℝ)) := ⟨le_rfl⟩

/-- The bilateral Chebyshev algebra at radius one. -/
abbrev Laurent := l1Chebyshev (1 : PosReal)
/-- Its even subalgebra. -/
abbrev EvenLaurent := l1Chebyshev.symmetricSubalgebra (1 : PosReal)

/-- Rational scalars act through `ℝ`. -/
scoped instance algebraRatLaurent : Algebra ℚ Laurent :=
  Algebra.compHom Laurent (algebraMap ℚ ℝ)
/-- Rational scalars act through `ℝ`. -/
scoped instance algebraRatEvenLaurent : Algebra ℚ EvenLaurent :=
  Algebra.compHom EvenLaurent (algebraMap ℚ ℝ)

/-- Rational scalars act through their real values. -/
private theorem scalar_eq (q : ℚ) (x : Laurent) : q • x = (q : ℝ) • x := rfl

/-- The index `k` goes to the unit atom at `k`. -/
private def atomHom : Multiplicative ℤ →* Laurent where
  toFun k := l1Chebyshev.single k.toAdd 1
  map_one' := lpOneAlg.one_eq_single_zero.symm
  map_mul' m n := by
    change l1Chebyshev.single (m.toAdd + n.toAdd) 1 = _
    rw [lpOneAlg.single_mul_single, mul_one]

/-- Finite Laurent evaluator into the installed Banach convolution algebra. -/
private def complete : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] Laurent :=
  AddMonoidAlgebra.lift ℚ Laurent ℤ atomHom

/-- The completion of a single atom is the corresponding atom of `l1Chebyshev 1`. -/
private theorem complete_single (n : ℤ) (q : ℚ) :
    complete (AddMonoidAlgebra.single n q) = l1Chebyshev.single n (q : ℝ) := by
  rw [complete, AddMonoidAlgebra.lift_single, scalar_eq]
  change (q : ℝ) • l1Chebyshev.single n 1 = _
  rw [← lpOneAlg.single_smul]

/-- The completion has norm at most the ℓ¹ mass. -/
private theorem complete_norm_le (p : AddMonoidAlgebra ℚ ℤ) :
    ‖complete p‖ ≤ (qNorm p : ℝ) := by
  rw [AddMonoidAlgebra.lift_unique complete]
  simp only [qNorm, Finsupp.sum, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [complete_single, scalar_eq, norm_smul, lpOneAlg.norm_single, geomFiberZ_weight]
  norm_num [show ((1 : PosReal) : ℝ) = 1 from rfl, Real.norm_eq_abs, Rat.cast_abs]
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]

/-- The inclusion of the even subalgebra as a rational algebra map. -/
private def includeEven : EvenLaurent →ₐ[ℚ] Laurent where
  toRingHom := (l1Chebyshev.symmetricSubalgebra (1 : PosReal)).val.toRingHom
  commutes' _ := rfl

/-- A rational algebra map commutes with the Legendre recurrence. -/
private theorem map_legendre {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (t : A) :
    ∀ n, f (legendre t n) = legendre (f t) n
  | 0 => by simp [legendre]
  | 1 => rfl
  | n + 2 => by
    simp only [legendre, map_smul, map_sub, map_mul, map_legendre f t n,
      map_legendre f t (n + 1)]

/-- A rational algebra map commutes with the center of Table 1. -/
theorem map_sourceCenter {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (t : A) :
    f (sourceCenter t) = sourceCenter (f t) := by
  simp only [sourceCenter, map_sub, map_smul, map_legendre]

/-- A rational algebra map commutes with the approximate inverse of Table 1. -/
private theorem map_sourceInverse {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (t : A) :
    f (sourceInverse t) = sourceInverse (f t) := by
  simp only [sourceInverse, map_add, map_smul, map_legendre]

/-- A rational algebra map commutes with the input of Table 1. -/
theorem map_sourceInput {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (t : A) :
    f (sourceInput t) = sourceInput (f t) := by
  simp only [sourceInput, map_sub, map_smul, map_ofNat, map_legendre]

/-- The even Laurent generator `(z + z⁻¹) / 2`. -/
abbrev evenGenerator : EvenLaurent := CrossGeometry.joukowskiGenSymm 1

/-- The finite value `2` decodes to `2`. -/
private theorem toAddMonoidAlgebra_two :
    FinCoeff.toAddMonoidAlgebra (2 : FinCoeff ℤ ℚ) = 2 := by
  change AddMonoidAlgebra.single 0 2 + 0 = 2
  rw [add_zero]
  exact map_ofNat (AddMonoidAlgebra.singleZeroRingHom (R := ℚ) (M := ℤ)) 2

/-- Decoding commutes with the Legendre recurrence. -/
@[simp] private theorem decode_legendre (t : FinCoeff ℤ ℚ) :
    ∀ n, FinCoeff.toAddMonoidAlgebra (legendre t n) = legendre t.toAddMonoidAlgebra n
  | 0 => by simp [legendre]
  | 1 => rfl
  | n + 2 => by simp only [legendre, FinCoeff.toAddMonoidAlgebra_smul,
      FinCoeff.toAddMonoidAlgebra_sub, FinCoeff.toAddMonoidAlgebra_mul,
      decode_legendre t n, decode_legendre t (n + 1)]

/-- The finite generator completes to the even Laurent generator. -/
private theorem complete_generator :
    complete qGenerator.toAddMonoidAlgebra = includeEven evenGenerator := by
  have hq : qGenerator.toAddMonoidAlgebra = AddMonoidAlgebra.single 1 (1/2) +
      AddMonoidAlgebra.single (-1) (1/2) := by
    rw [qGenerator, FinCoeff.toAddMonoidAlgebra_cons, FinCoeff.toAddMonoidAlgebra_cons,
      FinCoeff.toAddMonoidAlgebra_mk, List.map_nil, List.sum_nil, add_zero]
  rw [hq, map_add, complete_single, complete_single]
  change _ = (2 : ℝ)⁻¹ • (l1Chebyshev.single (ν := (1 : PosReal)) 1 1 + l1Chebyshev.single (-1) 1)
  rw [smul_add, ← lpOneAlg.single_smul, ← lpOneAlg.single_smul]
  norm_num

/-- The center of Table 1 at the even Laurent generator. -/
def center : EvenLaurent := sourceCenter evenGenerator
/-- The approximate inverse of Table 1 at the even Laurent generator. -/
def inverse : EvenLaurent := sourceInverse evenGenerator
/-- The input `2 − P₁ − P₅ / 2` at the even Laurent generator. -/
def input : EvenLaurent := sourceInput evenGenerator

/-- The center is the completion of its finite data. -/
private theorem center_eq : includeEven center = complete qCenter.toAddMonoidAlgebra := by
  rw [center, qCenter, map_sourceCenter, ← complete_generator]
  have hd : FinCoeff.toAddMonoidAlgebra (sourceCenter qGenerator) =
      sourceCenter qGenerator.toAddMonoidAlgebra := by
    simp only [sourceCenter, FinCoeff.toAddMonoidAlgebra_sub, FinCoeff.toAddMonoidAlgebra_smul,
      decode_legendre]
  rw [hd, map_sourceCenter]

/-- The approximate inverse is the completion of its finite data. -/
private theorem inverse_eq : includeEven inverse = complete qInverse.toAddMonoidAlgebra := by
  rw [inverse, qInverse, map_sourceInverse, ← complete_generator]
  have hd : FinCoeff.toAddMonoidAlgebra (sourceInverse qGenerator) =
      sourceInverse qGenerator.toAddMonoidAlgebra := by
    simp only [sourceInverse, FinCoeff.toAddMonoidAlgebra_add, FinCoeff.toAddMonoidAlgebra_smul,
      decode_legendre]
  rw [hd, map_sourceInverse]

/-- The input is the completion of its finite data. -/
private theorem input_eq : includeEven input = complete qInput.toAddMonoidAlgebra := by
  rw [input, qInput, map_sourceInput, ← complete_generator]
  have hd : FinCoeff.toAddMonoidAlgebra (sourceInput qGenerator) =
      sourceInput qGenerator.toAddMonoidAlgebra := by
    simp only [sourceInput, FinCoeff.toAddMonoidAlgebra_sub, toAddMonoidAlgebra_two,
      FinCoeff.toAddMonoidAlgebra_smul, decode_legendre]
  rw [hd, map_sourceInput]

/-- For data with indices in `[-N, N]`, the completion has norm at most `normOn N`. -/
private theorem complete_norm_le_of_bounded {p : FinCoeff ℤ ℚ} {N : ℕ} (h : bounded N p) :
    ‖complete p.toAddMonoidAlgebra‖ ≤ (normOn N p : ℝ) := by
  rw [← qNorm_eq h]
  exact complete_norm_le _

/-- The residual bound `‖a (c c − input)‖ ≤ 0.0651`. -/
private theorem yBound : ‖inverse * (center * center - input)‖ ≤ 0.0651 := by
  change ‖includeEven (inverse * (center * center - input))‖ ≤ _
  rw [map_mul, map_sub, map_mul, center_eq, inverse_eq, input_eq, ← map_mul, ← map_sub,
    ← map_mul]
  have h := complete_norm_le_of_bounded exact_table_checks.1
  have hq : ((normOn 15 residualQ : ℚ) : ℝ) ≤ 0.0651 := by
    simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.1.le
  simpa only [residualQ, FinCoeff.toAddMonoidAlgebra_mul, FinCoeff.toAddMonoidAlgebra_sub]
    using h.trans hq

/-- The defect bound `‖1 − 2 a c‖ ≤ 0.07545`. -/
private theorem defectBound : ‖1 - 2 * inverse * center‖ ≤ 0.07545 := by
  change ‖includeEven (1 - 2 * inverse * center)‖ ≤ _
  rw [map_sub, map_mul, map_mul, map_one, map_ofNat, center_eq, inverse_eq]
  have h := complete_norm_le_of_bounded exact_table_checks.2.2.1
  have hq : ((normOn 10 defectQ : ℚ) : ℝ) ≤ 0.07545 := by
    simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.2.2.1.le
  simpa only [defectQ, FinCoeff.toAddMonoidAlgebra_sub, FinCoeff.toAddMonoidAlgebra_mul,
    FinCoeff.toAddMonoidAlgebra_one, toAddMonoidAlgebra_two, map_sub, map_mul,
    map_one, map_ofNat] using h.trans hq

/-- The inverse bound `‖a‖ ≤ 0.5919`. -/
private theorem inverseBound : ‖inverse‖ ≤ 0.5919 := by
  change ‖includeEven inverse‖ ≤ _
  rw [inverse_eq]
  exact (complete_norm_le_of_bounded exact_table_checks.2.2.2.2.1).trans
    (by simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.1.le)

/-- The residual, defect and inverse bounds of the Table 1 data in the even Laurent norm. -/
theorem table1_solver_data :
    ‖inverse * (center * center - input)‖ ≤ 0.0651 ∧
    ‖1 - 2 * inverse * center‖ ≤ 0.07545 ∧ ‖inverse‖ ≤ 0.5919 :=
  ⟨yBound, defectBound, inverseBound⟩

/-- A lower bound on the constant coefficient of the center. -/
theorem const_bound : (1.3852 : ℝ) ≤ (centerConstant : ℝ) := by
  simpa only [Rat.cast_ofScientific] using
    (Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.2.2.2.le : ((1.3852 : ℚ) : ℝ) ≤ _)

/-- The constant coefficient of the center as an element of the even algebra. -/
def centerConstantEven : EvenLaurent := algebraMap ℚ _ centerConstant

/-- The center differs from its constant coefficient by at most `0.6043`. -/
theorem tailBound : ‖center - centerConstantEven‖ ≤ 0.6043 := by
  have hc : complete (AddMonoidAlgebra.single 0 centerConstant) =
      includeEven centerConstantEven := by
    rw [complete_single, centerConstantEven, AlgHom.commutes]
    change _ = (centerConstant : ℝ) • (1 : Laurent)
    rw [lpOneAlg.one_eq_single_zero, ← lpOneAlg.single_smul]
  have hd : FinCoeff.toAddMonoidAlgebra (FinCoeff.const centerConstant : FinCoeff ℤ ℚ) =
      AddMonoidAlgebra.single 0 centerConstant :=
    FinCoeff.toAddMonoidAlgebra_const _
  change ‖includeEven (center - centerConstantEven)‖ ≤ _
  rw [map_sub, center_eq, ← hc, ← hd, ← map_sub, ← FinCoeff.toAddMonoidAlgebra_sub]
  exact (complete_norm_le_of_bounded exact_table_checks.2.2.2.2.2.2.1).trans
    (by simpa only [Rat.cast_ofScientific] using
      Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.2.2.1.le)

/-- The even subalgebra is complete: it is the closed fixed set of the symmetrization. -/
scoped instance completeSpaceEvenLaurent : CompleteSpace EvenLaurent := by
  refine completeSpace_coe_iff_isComplete.mpr (IsClosed.isComplete ?_)
  have hs : (l1Chebyshev.symmetricSubalgebra (1 : PosReal) : Set Laurent) =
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

end ChaosSquareRoot
