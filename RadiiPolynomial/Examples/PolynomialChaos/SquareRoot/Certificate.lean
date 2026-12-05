import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Numbers
import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Joukowski
import RadiiPolynomial.Analysis.NormedAlgebra.FinCoeff
import RadiiPolynomial.Certification.Algebra.SquareRootData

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

open RadiiPolynomial.Legendre (evalRecurrence)

namespace ChaosSquareRoot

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

/-- The index `k` goes to the unit atom at `k`. -/
private def atomHom : Multiplicative ℤ →* Laurent where
  toFun k := l1Chebyshev.single k.toAdd 1
  map_one' := lpOneAlg.one_eq_single_zero.symm
  map_mul' m n := by
    change l1Chebyshev.single (m.toAdd + n.toAdd) 1 = _
    rw [lpOneAlg.single_mul_single, mul_one]

private abbrev decode (a : FinCoeff ℤ ℚ) : Laurent := FinCoeff.decode atomHom a

private theorem sound : CompPoly.ExactDecoder FinCoeff.ops decode :=
  FinCoeff.exactDecoder atomHom

private theorem decode_add (a b : FinCoeff ℤ ℚ) : decode (a + b) = decode a + decode b :=
  sound.add a b
private theorem decode_sub (a b : FinCoeff ℤ ℚ) : decode (a - b) = decode a - decode b :=
  sound.sub a b
private theorem decode_mul (a b : FinCoeff ℤ ℚ) : decode (a * b) = decode a * decode b :=
  sound.mul a b
private theorem decode_scale (q : ℚ) (a : FinCoeff ℤ ℚ) :
    decode (q • a) = (q : ℝ) • decode a := sound.scale q a
private theorem decode_const (q : ℚ) :
    decode (FinCoeff.const q) = algebraMap ℝ Laurent (q : ℝ) :=
  sound.constant q

/-- The inclusion of the even subalgebra as a rational algebra map. -/
private def includeEven : EvenLaurent →ₐ[ℚ] Laurent where
  toRingHom := (l1Chebyshev.symmetricSubalgebra (1 : PosReal)).val.toRingHom
  commutes' _ := rfl

/-- A rational algebra map commutes with the Legendre recurrence. -/
private theorem map_legendre {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (t : A) :
    ∀ n, f (evalRecurrence t n) = evalRecurrence (f t) n
  | 0 => by simp [evalRecurrence]
  | 1 => rfl
  | n + 2 => by
    simp only [evalRecurrence, map_smul, map_sub, map_mul, map_legendre f t n,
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

/-- Decoding commutes with the Legendre recurrence at the finite generator. -/
private theorem decode_legendre (a : FinCoeff ℤ ℚ) :
    ∀ n, decode (evalRecurrence a n) = evalRecurrence (decode a) n
  | 0 => by
    change decode (FinCoeff.const 1) = 1
    rw [decode_const, Rat.cast_one, map_one]
  | 1 => rfl
  | n + 2 => by
    simp only [evalRecurrence, decode_scale, decode_sub, decode_mul, decode_legendre a n,
      decode_legendre a (n + 1)]
    rfl

/-- The finite generator decodes to the even Laurent generator. -/
private theorem decode_generator : decode qGenerator = includeEven evenGenerator := by
  unfold decode qGenerator
  rw [FinCoeff.decode_cons, FinCoeff.decode_cons, FinCoeff.decode_nil, add_zero]
  change ((1 / 2 : ℚ) : ℝ) • l1Chebyshev.single (ν := (1 : PosReal)) 1 1 +
    ((1 / 2 : ℚ) : ℝ) • l1Chebyshev.single (-1) 1 =
    (2 : ℝ)⁻¹ • (l1Chebyshev.single (ν := (1 : PosReal)) 1 1 + l1Chebyshev.single (-1) 1)
  rw [smul_add]
  norm_num

/-- The center of Table 1 at the even Laurent generator. -/
def center : EvenLaurent := sourceCenter evenGenerator
/-- The approximate inverse of Table 1 at the even Laurent generator. -/
def inverse : EvenLaurent := sourceInverse evenGenerator
/-- The input `2 − P₁ − P₅ / 2` at the even Laurent generator. -/
def input : EvenLaurent := sourceInput evenGenerator

/-- The center is the decoding of its finite Laurent data. -/
private theorem center_eq : includeEven center = decode qCenter := by
  rw [center, qCenter, map_sourceCenter, ← decode_generator]
  simp only [sourceCenter, decode_sub, decode_scale, decode_legendre]
  rfl

/-- The approximate inverse is the decoding of its finite Laurent data. -/
private theorem inverse_eq : includeEven inverse = decode qInverse := by
  rw [inverse, qInverse, map_sourceInverse, ← decode_generator]
  simp only [sourceInverse, decode_add, decode_scale, decode_legendre]
  rfl

/-- The input is the decoding of its finite Laurent data. -/
private theorem input_eq : includeEven input = decode qInput := by
  rw [input, qInput, map_sourceInput, ← decode_generator]
  simp only [sourceInput, decode_sub, decode_scale, decode_legendre]
  rw [show (2 : FinCoeff ℤ ℚ) = FinCoeff.const 2 from rfl, decode_const, Rat.cast_ofNat, map_ofNat]
  rfl

/-- On the checked support, the executable interval mass bounds the norm. -/
private theorem norm_decode_le {p : FinCoeff ℤ ℚ} {N : ℕ} (h : bounded N p) :
    ‖decode p‖ ≤ (normOn N p : ℝ) := by
  have hlen : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  have hmass : FiniteSynthesis.mass (Finset.Icc (-(N : ℤ)) N) (fun _ => 1) p.coeff =
      normOn N p := by
    rw [FiniteSynthesis.mass, Int.Icc_eq_finset_map, hlen, Finset.sum_map, normOn,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => |p.coeff ((i : ℤ) - N)|)]
    simp only [mul_one, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, sub_eq_add_neg, add_comm]
  have hout (k : ℤ) (hk : k ∉ Finset.Icc (-(N : ℤ)) N) : p.coeff k = 0 := by
    rw [Finset.mem_Icc] at hk
    exact coeff_zero_of_outside p h (by omega)
  rw [← hmass, decode, FinCoeff.decode_eq_eval atomHom p _ hout]
  apply FiniteSynthesis.norm_eval_le
  intro i _
  change ‖l1Chebyshev.single (ν := (1 : PosReal)) i 1‖ ≤ ((1 : ℚ) : ℝ)
  rw [lpOneAlg.norm_single, geomFiberZ_weight]
  norm_num [show ((1 : PosReal) : ℝ) = 1 from rfl]

/-- The residual, defect and inverse bounds of the Table 1 data in the even Laurent norm. -/
theorem table1_solver_data :
    ‖inverse * (center * center - input)‖ ≤ 0.0651 ∧
    ‖1 - 2 * inverse * center‖ ≤ 0.07545 ∧ ‖inverse‖ ≤ 0.5919 := by
  change ‖includeEven (inverse * (center * center - input))‖ ≤ _ ∧
    ‖includeEven (1 - 2 * inverse * center)‖ ≤ _ ∧ ‖includeEven inverse‖ ≤ _
  simp only [map_mul, map_sub, map_one, map_ofNat, inverse_eq, center_eq, input_eq]
  refine SquareRoot.bounds_of_exactDecoder sound qInverse qCenter qInput
    (Y := 0.0651) (Z := 0.07545) (C := 0.5919) ?_ ?_ ?_
  · rw [← residualQ]
    exact (norm_decode_le exact_table_checks.1).trans
      (by simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.1.le)
  · rw [← defectQ]
    exact (norm_decode_le exact_table_checks.2.2.1).trans
      (by simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.2.2.1.le)
  · exact (norm_decode_le exact_table_checks.2.2.2.2.1).trans
      (by simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.1.le)

/-- A lower bound on the constant coefficient of the center. -/
theorem const_bound : (1.3852 : ℝ) ≤ (centerConstant : ℝ) := by
  simpa only [Rat.cast_ofScientific] using
    (Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.2.2.2.le : ((1.3852 : ℚ) : ℝ) ≤ _)

/-- The constant coefficient of the center as an element of the even algebra. -/
def centerConstantEven : EvenLaurent := algebraMap ℚ _ centerConstant

/-- The center differs from its constant coefficient by at most `0.6043`. -/
theorem tailBound : ‖center - centerConstantEven‖ ≤ 0.6043 := by
  have hc : decode (FinCoeff.const centerConstant) = includeEven centerConstantEven := by
    rw [decode_const, centerConstantEven, AlgHom.commutes]
    rfl
  change ‖includeEven (center - centerConstantEven)‖ ≤ _
  rw [map_sub, center_eq, ← hc, ← decode_sub]
  exact (norm_decode_le exact_table_checks.2.2.2.2.2.2.1).trans
    (by simpa only [Rat.cast_ofScientific] using Rat.cast_le.mpr exact_table_checks.2.2.2.2.2.2.2.1.le)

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
